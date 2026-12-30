import MarkedFlipAssembly
import MarkedFlipProjection

/-!
From a free side of the original cone to an oriented replacement.
The shared triangle has exactly two owners. The two used lateral faces
determine the ordering of the endpoints of the free side.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

/-- An unordered face-to-face cone on a supported surface. Each base
is on a support strictly above the apex. These data do not supply a
traversal or any replacement cells. -/
structure ConeMesh (p : Space) (A : Finset Space) (old : Set (Finset Space)) : Prop where
  tetra : ∀ X ∈ old, X.card = 4 ∧ X ⊆ A ∧ affineSpan ℝ (X : Set Space) = ⊤ ∧ p ∈ X
  covers : ∀ x ∈ convexHull ℝ (A : Set Space), ∃ X ∈ old, x ∈ convexHull ℝ (X : Set Space)
  meets : ∀ X ∈ old, ∀ Y ∈ old, Fits X Y
  support : ∀ X ∈ old, ∃ (L : Space →ₗ[ℝ] ℝ) (b : ℝ),
    L p < b ∧ (∀ u ∈ X, u ≠ p → L u = b) ∧ ∀ u ∈ A, L u ≤ b

/-- A side of a base triangle corresponds to a three-vertex lateral
face of the cone, identified by the three vertices including p. -/
structure Lateral (p : Space) (X F : Finset Space) : Prop where
  three : F.card = 3
  sub : F ⊆ X
  apex : p ∈ F

/-- The diagonals of the two base triangles cross in projection.
No labeling of the desired entry and exit is imposed. -/
def FreePair (p : Space) (X Y : Finset Space) : Prop :=
  ∃ a b c d, X = {p,a,b,c} ∧ Y = {p,a,b,d} ∧ ProjectedCross p a b c d

/-- The only two original cells containing a common lateral triangle. -/
structure SharedSide (p : Space) (old : Set (Finset Space)) (X Y S : Finset Space) : Prop where
  lateral : Lateral p X S
  inside : S ⊆ Y
  only : ∀ Z ∈ old, S ⊆ Z → Z = X ∨ Z = Y

/-- A visited cell has two used faces E and F. There is exactly one
remaining lateral face, shared with its chosen omission. -/
structure Spare (p : Space) (old : Set (Finset Space)) (X Y E F S : Finset Space) :
    Prop extends SharedSide p old X Y S where
  not_enter : S ≠ E
  not_leave : S ≠ F
  remaining : ∀ T, Lateral p X T → T ≠ E → T ≠ F → T = S

/-- Ownership is expressed on the original cells. The output order
is oriented to enter at E and leave at F. -/
structure Replacement {p : Space} (B : Piece p) (X Y E F : Finset Space) : Prop where
  owns : ∀ Z, B.hasOld Z ↔ Z = X ∨ Z = Y
  first : B.enter = E
  last : B.leave = F
  count : B.skipped = 1

variable {p a b c d : Space} {A X Y Z E F S T : Finset Space} {old : Set (Finset Space)}

theorem Lateral.options (h : Lateral p {p,a,b,c} S)
    (four : ({p,a,b,c} : Finset Space).card = 4) :
    S = {p,a,b} ∨ S = {p,a,c} ∨ S = {p,b,c} := by
  have short : ∀ x y : Space, S ⊆ {p,x,y} → S = {p,x,y} := by
    intro x y sub
    exact Finset.eq_of_subset_of_card_le sub (by rw [h.three]; exact Finset.card_le_three)
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · have hc : c ∉ S := by
        intro hc
        have sub : ({p,a,b,c} : Finset Space) ⊆ S := by
          simp [Finset.insert_subset_iff, h.apex, ha, hb, hc]
        have card := Finset.card_le_card sub
        rw [four,h.three] at card
        omega
      left
      apply short
      intro x hx
      have mem := h.sub hx
      have ne : x ≠ c := fun e => hc (e ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem ⊢
      tauto
    · right; left
      apply short
      intro x hx
      have mem := h.sub hx
      have ne : x ≠ b := fun e => hb (e ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem ⊢
      tauto
  · right; right
    apply short
    intro x hx
    have mem := h.sub hx
    have ne : x ≠ a := fun e => ha (e ▸ hx)
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem ⊢
    tauto

theorem ProjectedCross.swap_ab (h : ProjectedCross p a b c d) :
    ProjectedCross p b a c d := by
  obtain ⟨sa,sb,sc,sd,ha,hb,hc,hd,cross⟩ := h
  refine ⟨sb,sa,sc,sd,hb,ha,hc,hd,?_⟩
  rw [openSegment_symm ℝ (rayPoint p b sb) (rayPoint p a sa)]
  exact cross

/-- The support of the host already distinguishes the genuine edge
from a facet diagonal. The original host alone supplies full span. -/
theorem ConeMesh.exchange (mesh : ConeMesh p A old)
    (host : ({p,a,b,c} : Finset Space) ∈ old) (omitCell : ({p,a,b,d} : Finset Space) ∈ old)
    (free : ProjectedCross p a b c d) :
    ∃ n : ℕ, ∃ t : Fin n → Finset Space, Exchange (points p a b c d) t := by
  obtain ⟨L,level,below,onPlane,inside⟩ := mesh.support _ host
  obtain ⟨four,sub,span,_⟩ := mesh.tetra _ host
  have na : a ≠ p := by
    intro e
    have h : ({p,a,b,c} : Finset Space) ⊆ {p,b,c} := by simp [e,Finset.insert_subset_iff]
    have le := (Finset.card_le_card h).trans Finset.card_le_three
    omega
  have nb : b ≠ p := by
    intro e
    have h : ({p,a,b,c} : Finset Space) ⊆ {p,a,c} := by simp [e,Finset.insert_subset_iff]
    have le := (Finset.card_le_card h).trans Finset.card_le_three
    omega
  have full : affineSpan ℝ ({p,a,b,c,d} : Set Space) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← span]
    apply affineSpan_mono
    simp [Set.insert_subset_iff]
  have e : L a = level := onPlane a (by simp) na
  have e' : L b = L a := (onPlane b (by simp) nb).trans e.symm
  have leC : L c ≤ L a := (inside c (sub (by simp))).trans_eq e.symm
  have leD : L d ≤ L a := (inside d ((mesh.tetra _ omitCell).2.1 (by simp))).trans_eq e.symm
  obtain ⟨w,s,_⟩ := free.signed full L (below.trans_eq e.symm) e' leC leD
  rcases eq_or_lt_of_le s.apex with flat | strict
  · exact ⟨2,switched _,s.flat flat.symm⟩
  · exact ⟨3,around _,s.strict strict⟩

/-- The marked triangle lies on a proper support of the solid. The
support is allowed to contain additional vertices. -/
def BoundaryMark (A T : Finset Space) : Prop :=
  ∃ (L : Space →ₗ[ℝ] ℝ) (b : ℝ), (∀ v ∈ T, L v = b) ∧
    (∀ v ∈ A, L v ≤ b) ∧ ∃ x : Space, b < L x

/-- A projected free side cannot be on the rim. If its shared
triangle were on a support, the relation would let us approach it
from the forbidden side through the local hull. -/
theorem ConeMesh.not_rim (mesh : ConeMesh p A old)
    (host : ({p,a,b,c} : Finset Space) ∈ old) (omitCell : ({p,a,b,d} : Finset Space) ∈ old)
    (free : ProjectedCross p a b c d) : ¬ BoundaryMark A {p,a,b} := by
  rintro ⟨L,level,tight,upper,x,hx⟩
  obtain ⟨n,t,f⟩ := mesh.exchange host omitCell free
  obtain ⟨w,s,_⟩ := f.omissions
  let P := points p a b c d
  let F : Finset Space := {p,a,b}
  have base : ∀ i, 0 ≤ w i → P i ∈ (F : Set Space) := by
    intro i hi
    change P i ∈ ({P 0,P 1,P 2} : Finset Space)
    rw [← shared (P := P) s.inj]
    exact Finset.mem_inter.mpr ⟨(cell_mem s.inj).mpr (fun e => not_le_of_gt s.host (e ▸ hi)),
      (cell_mem s.inj).mpr (fun e => not_le_of_gt s.neighbor (e ▸ hi))⟩
  have all : range P ⊆ (A : Set Space) := by
    rw [show P = points p a b c d from rfl, points_range]
    have h := (mesh.tetra _ host).2.1
    have k := (mesh.tetra _ omitCell).2.1
    have pa : p ∈ A := h (by simp)
    have aa : a ∈ A := h (by simp)
    have ba : b ∈ A := h (by simp)
    have ca : c ∈ A := h (by simp)
    have da : d ∈ A := k (by simp)
    simp [Set.insert_subset_iff,pa,aa,ba,ca,da]
  obtain ⟨z,hz,α,β,ha,_,one,hy⟩ :=
    s.toRelation.approach ⟨0,s.apex⟩ ⟨3,s.host⟩ base x
  have atLevel : L z = level :=
    convexHull_min (show (F : Set Space) ⊆ {u | L u = level} from tight)
      (convex_hyperplane L.isLinear level) hz
  have le : L (α • x + β • z) ≤ level :=
    convexHull_min (show (A : Set Space) ⊆ {u | L u ≤ level} from upper)
      (convex_halfSpace_le L.isLinear level) (convexHull_mono all hy)
  simp only [map_add,map_smul,smul_eq_mul,atLevel] at le
  rw [show β = 1-α by linarith only [one]] at le
  linarith only [le,mul_pos ha (sub_pos.mpr hx)]

theorem ConeMesh.shared_side (mesh : ConeMesh p A old)
    (host : ({p,a,b,c} : Finset Space) ∈ old) (omitCell : ({p,a,b,d} : Finset Space) ∈ old)
    (free : ProjectedCross p a b c d) :
    SharedSide p old {p,a,b,c} {p,a,b,d} {p,a,b} := by
  obtain ⟨n,t,f⟩ := mesh.exchange host omitCell free
  obtain ⟨w,s,_⟩ := f.omissions
  have three : ({p,a,b} : Finset Space).card = 3 := by
    let P := points p a b c d
    change ({P 0,P 1,P 2} : Finset Space).card = 3
    rw [← shared (P := P) s.inj]
    exact cell_inter_card s.inj (by decide)
  refine ⟨⟨three,by simp [Finset.insert_subset_iff],by simp⟩,
    by simp [Finset.insert_subset_iff],?_⟩
  intro Z hz sub
  by_cases h : Z = {p,a,b,c}
  · exact Or.inl h
  by_cases k : Z = {p,a,b,d}
  · exact Or.inr k
  obtain ⟨four,_,full,apex⟩ := mesh.tetra Z hz
  have outside : Exterior (points p a b c d) Z := by
    refine ⟨four,full,apex,?_,?_⟩
    · intro i
      fin_cases i
      · exact h
      · exact k
    · intro i
      fin_cases i
      · exact mesh.meets Z hz _ host
      · exact mesh.meets Z hz _ omitCell
  have both : a ∈ Z ∧ b ∈ Z := ⟨sub (by simp),sub (by simp)⟩
  exact (f.no_third outside both).elim

private theorem ConeMesh.oriented (mesh : ConeMesh p A old)
    (host : ({p,a,b,c} : Finset Space) ∈ old) (omitCell : ({p,a,b,d} : Finset Space) ∈ old)
    (free : ProjectedCross p a b c d) :
    ∃ B : Piece p, Replacement B {p,a,b,c} {p,a,b,d} {p,a,c} {p,b,c} := by
  obtain ⟨n,t,f⟩ := mesh.exchange host omitCell free
  refine ⟨.pair (points p a b c d) rfl n t f, ?_, rfl, rfl, rfl⟩
  intro Z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private theorem orientation {α : Type} {x y l r : α} (hx : x = l ∨ x = r)
    (hy : y = l ∨ y = r) (ne : x ≠ y) :
    (x = l ∧ y = r) ∨ (x = r ∧ y = l) := by
  rcases hx with hl | hr <;> rcases hy with hl' | hr'
  · exact (ne (hl.trans hl'.symm)).elim
  · exact Or.inl ⟨hl,hr'⟩
  · exact Or.inr ⟨hr,hl'⟩
  · exact (ne (hr.trans hr'.symm)).elim

/-- Orient either way according to the incoming and outgoing contacts.
A chosen omission must use a side that is free of those contacts. -/
theorem ConeMesh.prepare (mesh : ConeMesh p A old) (hx : X ∈ old) (hy : Y ∈ old)
    (free : FreePair p X Y) (entry : Lateral p X E) (exit : Lateral p X F) (ne : E ≠ F)
    (unused : ∀ S, SharedSide p old X Y S → ¬ BoundaryMark A S → S ≠ E ∧ S ≠ F) :
    (∃ S, Spare p old X Y E F S) ∧ ∃ B : Piece p, Replacement B X Y E F := by
  obtain ⟨a,b,c,d,rfl,rfl,cross⟩ := free
  have side := mesh.shared_side hx hy cross
  obtain ⟨se,sf⟩ := unused _ side (mesh.not_rim hx hy cross)
  have four := (mesh.tetra _ hx).1
  have order := orientation ((entry.options four).resolve_left se.symm)
    ((exit.options four).resolve_left sf.symm) ne
  constructor
  · refine ⟨_,side,se,sf,?_⟩
    intro T shape te tf
    rcases shape.options four with eq | eq | eq
    · exact eq
    · rcases order with h | h
      · exact (te (eq.trans h.1.symm)).elim
      · exact (tf (eq.trans h.2.symm)).elim
    · rcases order with h | h
      · exact (tf (eq.trans h.2.symm)).elim
      · exact (te (eq.trans h.1.symm)).elim
  · rcases order with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]
      exact mesh.oriented hx hy cross
    · rw [e,f]
      have h1 : ({p,b,a,c} : Finset Space) ∈ old := by rw [Finset.insert_comm b a]; exact hx
      have h2 : ({p,b,a,d} : Finset Space) ∈ old := by rw [Finset.insert_comm b a]; exact hy
      have q := mesh.oriented h1 h2 cross.swap_ab
      rw [Finset.insert_comm b a, Finset.insert_comm b a] at q
      exact q

theorem Spare.unique (s : Spare p old X Y E F S) (t : Spare p old X Z E F T)
    (mem : Z ∈ old) (ne : Z ≠ X) : Y = Z := by
  have eq := s.remaining T t.lateral t.not_enter t.not_leave
  have sub : S ⊆ Z := eq ▸ t.inside
  exact ((s.only Z mem sub).resolve_left ne).symm

#print axioms ConeMesh.not_rim
#print axioms ConeMesh.prepare
#print axioms Spare.unique

end PolytopeGeometry.MarkedFlip
