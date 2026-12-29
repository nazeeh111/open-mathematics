import FiveSite
import FacetNeighborFlip
import Mathlib.Tactic.FinCases

/-!
The local marked exchange. Labels 0,1,2,3,4 mean p,a,b,c,d.
The original pair is pabc, pabd. The input uses only a spanning
condition and a crossing of the indicated open segment and triangle,
or of two open diagonals. No output tetrahedron is assumed nondegenerate.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

def points (p a b c d : Space) : Points := ![p, a, b, c, d]

def original (P : Points) : Fin 2 → Finset Space :=
  ![{P 0, P 1, P 2, P 3}, {P 0, P 1, P 2, P 4}]

def around (P : Points) : Fin 3 → Finset Space :=
  ![{P 0, P 1, P 3, P 4}, {P 1, P 2, P 3, P 4}, {P 0, P 2, P 3, P 4}]

def switched (P : Points) : Fin 2 → Finset Space :=
  ![{P 0, P 1, P 3, P 4}, {P 0, P 2, P 3, P 4}]

/-- The sign of the apex coefficient distinguishes the two moves.
The other four signs are all strict, also on a planar quadrilateral. -/
structure Signed (P : Points) (w : Mass) : Prop extends FiveSite.Relation P w where
  apex : 0 ≤ w 0
  left : 0 < w 1
  right : 0 < w 2
  host : w 3 < 0
  neighbor : w 4 < 0

/-- The marked triangle belongs to exactly the stated cell both before
and after the change. Indices use zero-based numbering. -/
structure Contact (P : Points) {n : ℕ} (path : Fin n → Finset Space)
    (triangle : Finset Space) (oldIndex newIndex : ℕ) : Prop where
  three : triangle.card = 3
  before : ∀ i, triangle ⊆ original P i ↔ i.val = oldIndex
  after : ∀ j, triangle ⊆ path j ↔ j.val = newIndex

/-- Both traversals fill the same solid. The two host contacts are pac
and pbc. The two remaining lateral triangles pad and pbd also survive. -/
structure Exchange (P : Points) {n : ℕ} (path : Fin n → Finset Space) : Prop where
  old : HamiltonianMesh (vertices P) (original P)
  new : HamiltonianMesh (vertices P) path
  enter : Contact P path {P 0, P 1, P 3} 0 0
  leave : Contact P path {P 0, P 2, P 3} 0 (n - 1)
  otherLeft : Contact P path {P 0, P 1, P 4} 1 0
  otherRight : Contact P path {P 0, P 2, P 4} 1 (n - 1)
  size : n = 2 ∨ n = 3
  omissions : ∃ w, Signed P w ∧ ∀ j, ∃ i, 0 < w i ∧ path j = cell P i

variable {P : Points} {w : Mass} {n : ℕ} {path : Fin n → Finset Space}

theorem Exchange.same_region (f : Exchange P path) :
    (⋃ i, convexHull ℝ (original P i : Set Space)) =
    (⋃ j, convexHull ℝ (path j : Set Space)) :=
  f.old.covers.trans f.new.covers.symm

theorem Signed.inj (s : Signed P w) : Function.Injective P := by
  apply s.toRelation.injective
  have many : ∀ a b : Site, ∃ k, (k = 1 ∨ k = 2 ∨ k = 3) ∧ a ≠ k ∧ b ≠ k := by decide
  intro a b
  obtain ⟨k, h, ha, hb⟩ := many a b
  refine ⟨k, ?_, ha, hb⟩
  rcases h with rfl | rfl | rfl
  · exact s.left.ne'
  · exact s.right.ne'
  · exact s.host.ne

theorem points_range (p a b c d : Space) :
    range (points p a b c d) = ({p, a, b, c, d} : Set Space) := by
  rw [← coe_vertices, vertices,
    show (Finset.univ : Finset Site) = {0,1,2,3,4} by decide]
  simp [points]

theorem cell_zero (P : Points) : cell P 0 = {P 1, P 2, P 3, P 4} := by
  rw [cell, show Finset.univ.erase (0 : Site) = {1,2,3,4} by decide]
  simp

theorem cell_one (P : Points) : cell P 1 = {P 0, P 2, P 3, P 4} := by
  rw [cell, show Finset.univ.erase (1 : Site) = {0,2,3,4} by decide]
  simp

theorem cell_two (P : Points) : cell P 2 = {P 0, P 1, P 3, P 4} := by
  rw [cell, show Finset.univ.erase (2 : Site) = {0,1,3,4} by decide]
  simp

theorem cell_three (P : Points) : cell P 3 = {P 0, P 1, P 2, P 4} := by
  rw [cell, show Finset.univ.erase (3 : Site) = {0,1,2,4} by decide]
  simp

theorem cell_four (P : Points) : cell P 4 = {P 0, P 1, P 2, P 3} := by
  rw [cell, show Finset.univ.erase (4 : Site) = {0,1,2,3} by decide]
  simp

def oldOrder : Fin 2 → Site := ![4, 3]
def strictOrder : Fin 3 → Site := ![2, 0, 1]
def flatOrder : Fin 2 → Site := ![2, 1]

theorem original_cells (P : Points) : original P = fun j => cell P (oldOrder j) := by
  funext j
  fin_cases j
  · exact (cell_four P).symm
  · exact (cell_three P).symm

theorem around_cells (P : Points) : around P = fun j => cell P (strictOrder j) := by
  funext j
  fin_cases j
  · exact (cell_two P).symm
  · exact (cell_zero P).symm
  · exact (cell_one P).symm

theorem switched_cells (P : Points) : switched P = fun j => cell P (flatOrder j) := by
  funext j
  fin_cases j
  · exact (cell_two P).symm
  · exact (cell_one P).symm

theorem Signed.input (s : Signed P w) : HamiltonianMesh (vertices P) (original P) := by
  rw [original_cells]
  apply s.toRelation.neg.mesh s.inj oldOrder (by decide) (by unfold Function.Injective; decide)
  have h : ∀ i, (∃ j, oldOrder j = i) ↔ i = 3 ∨ i = 4 := by decide
  intro i
  rw [h, Pi.neg_apply, neg_pos]
  fin_cases i <;> simp [s.host, s.neighbor, not_lt_of_ge s.apex,
    not_lt_of_ge s.left.le, not_lt_of_ge s.right.le]

theorem face_iff (inj : Function.Injective P) (i j k : Site) :
    cell P i ∩ cell P j ⊆ cell P k ↔ k = i ∨ k = j := by
  constructor
  · intro sub
    by_contra h
    have hk : P k ∈ cell P i ∩ cell P j :=
      Finset.mem_inter.mpr ⟨(cell_mem inj).mpr (fun e => h (.inl e)),
        (cell_mem inj).mpr (fun e => h (.inr e))⟩
    exact (cell_mem inj).mp (sub hk) rfl
  · rintro (rfl | rfl)
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right

private theorem contact_of_labels (inj : Function.Injective P) (order : Fin n → Site)
    (i j : Site) (ne : i ≠ j) (oi ni : ℕ) (a b c : Site)
    (labels : (Finset.univ.erase i) ∩ (Finset.univ.erase j) = {a,b,c})
    (before : ∀ x, oldOrder x = i ∨ oldOrder x = j ↔ x.val = oi)
    (after : ∀ x, order x = i ∨ order x = j ↔ x.val = ni) :
    Contact P (fun x => cell P (order x)) {P a, P b, P c} oi ni := by
  have f : cell P i ∩ cell P j = {P a, P b, P c} := by
    rw [cell, cell, ← Finset.image_inter _ _ inj, labels]
    simp
  rw [← f]
  refine ⟨cell_inter_card inj ne, ?_, fun x => (face_iff inj i j _).trans (after x)⟩
  rw [original_cells]
  exact fun x => (face_iff inj i j _).trans (before x)

/-- The order is specified by its omitted sites. Sites b and a must
be omitted first and last, respectively, to realize both marked contacts. -/
private theorem Signed.in_order (s : Signed P w) (order : Fin n → Site)
    (size : n = 2 ∨ n = 3) (inj : Function.Injective order)
    (sites : ∀ i, 0 < w i ↔ ∃ j, order j = i)
    (first : ∀ x, order x = 2 ↔ x.val = 0) (last : ∀ x, order x = 1 ↔ x.val = n - 1) :
    Exchange P (fun x => cell P (order x)) := by
  have pos (x : Fin n) := (sites _).mpr ⟨x, rfl⟩
  have no3 (x : Fin n) : order x ≠ 3 := fun e => not_le_of_gt s.host (e ▸ (pos x).le)
  have no4 (x : Fin n) : order x ≠ 4 := fun e => not_le_of_gt s.neighbor (e ▸ (pos x).le)
  refine ⟨s.input, s.toRelation.mesh s.inj order (by omega) inj sites,
    ?_, ?_, ?_, ?_, size, w, s, fun j => ⟨order j, pos j, rfl⟩⟩
  · exact contact_of_labels s.inj order 2 4 (by decide) 0 0 0 1 3 (by decide) (by decide)
      (fun x => by rw [or_iff_left (no4 x), first])
  · exact contact_of_labels s.inj order 1 4 (by decide) 0 (n-1) 0 2 3 (by decide) (by decide)
      (fun x => by rw [or_iff_left (no4 x), last])
  · exact contact_of_labels s.inj order 2 3 (by decide) 1 0 0 1 4 (by decide) (by decide)
      (fun x => by rw [or_iff_left (no3 x), first])
  · exact contact_of_labels s.inj order 1 3 (by decide) 1 (n-1) 0 2 4 (by decide) (by decide)
      (fun x => by rw [or_iff_left (no3 x), last])

theorem Signed.strict (s : Signed P w) (h : 0 < w 0) : Exchange P (around P) := by
  rw [around_cells]
  apply s.in_order strictOrder (by decide) (by unfold Function.Injective; decide) _
    (by decide) (by decide)
  have label : ∀ i, (∃ j, strictOrder j = i) ↔ i = 0 ∨ i = 1 ∨ i = 2 := by decide
  intro i
  rw [label]
  fin_cases i <;> simp [h, s.left, s.right, not_lt_of_ge s.host.le, not_lt_of_ge s.neighbor.le]

theorem Signed.flat (s : Signed P w) (h : w 0 = 0) : Exchange P (switched P) := by
  rw [switched_cells]
  apply s.in_order flatOrder (by decide) (by unfold Function.Injective; decide) _
    (by decide) (by decide)
  have label : ∀ i, (∃ j, flatOrder j = i) ↔ i = 1 ∨ i = 2 := by decide
  intro i
  rw [label]
  fin_cases i <;> simp [h, s.left, s.right, not_lt_of_ge s.host.le, not_lt_of_ge s.neighbor.le]

variable {p a b c d : Space}

theorem signed_of_barycentric (full : affineSpan ℝ ({p,a,b,c,d} : Set Space) = ⊤)
    {α β γ μ ν : ℝ} (hp : 0 ≤ α) (ha : 0 < β) (hb : 0 < γ) (hc : 0 < μ) (hd : 0 < ν)
    (ab : α + β + γ = 1) (cd : μ + ν = 1)
    (eq : ∀ i, μ * c i + ν * d i = α * p i + β * a i + γ * b i) :
    Signed (points p a b c d) ![α, β, γ, -μ, -ν] := by
  refine ⟨⟨by rw [points_range, full], ?_, ?_⟩, hp, ha, hb, neg_neg_of_pos hc, neg_neg_of_pos hd⟩
  · simp [Fin.sum_univ_succ]
    linarith
  · funext i
    simp [points, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [eq i]

/-- The strict 2-to-3 move. The existing StrictCross predicate is an
open segment through the relative interior of the marked common face. -/
theorem strict_change (full : affineSpan ℝ ({p,a,b,c,d} : Set Space) = ⊤)
    (cross : FacetNeighborFlip.StrictCross c d p a b) :
    Exchange (points p a b c d) (around (points p a b c d)) := by
  obtain ⟨μ,ν,α,β,γ,hc,hd,hp,ha,hb,cd,ab,eq⟩ := cross
  exact (signed_of_barycentric full hp.le ha hb hc hd ab cd eq).strict hp

/-- A boundary diagonal change. The crossing forces a quadrilateral
in a plane, with the apex off that plane by full-dimensionality. -/
theorem diagonal_change (full : affineSpan ℝ ({p,a,b,c,d} : Set Space) = ⊤)
    (cross : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) :
    Exchange (points p a b c d) (switched (points p a b c d)) := by
  obtain ⟨x, ⟨β,γ,ha,hb,ab,eq⟩, μ,ν,hc,hd,cd,eq'⟩ := cross
  have h : ∀ i, μ * c i + ν * d i = 0 * p i + β * a i + γ * b i := by
    intro i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (eq'.trans eq.symm) i
  exact (signed_of_barycentric full le_rfl ha hb hc hd (by rw [zero_add, ab]) cd h).flat rfl

end PolytopeGeometry.MarkedFlip
