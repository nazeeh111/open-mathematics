import MarkedFlipInterface
import MarkedFlipOrder

/-!
Substitute marked exchanges in a finite host order. Each position
contains either one retained cone or an original pair with a verified
exchange. The input interfaces are the triangles of the host order.
No incidences between the output cells are assumed.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

structure Retained (p : Space) (X enter leave : Finset Space) : Prop where
  four : X.card = 4
  full : affineSpan ℝ (X : Set Space) = ⊤
  apex : p ∈ X
  entry : enter.card = 3 ∧ enter ⊆ X
  exit : leave.card = 3 ∧ leave ⊆ X

/-- Each pair is oriented by labeling the entry end of ab as a and
the exit end as b. A retained cone has explicit entry and exit faces. -/
inductive Piece (p : Space)
  | keep (X E F : Finset Space) (h : Retained p X E F)
  | pair (P : Points) (apex : P 0 = p) (n : ℕ) (t : Fin n → Finset Space) (f : Exchange P t)

namespace Piece

variable {p : Space}

def size : Piece p → ℕ
  | .keep .. => 1
  | .pair _ _ n _ _ => n

def skipped : Piece p → ℕ
  | .keep .. => 0
  | .pair .. => 1

def cells : (B : Piece p) → Fin B.size → Finset Space
  | .keep X _ _ _ => fun _ => X
  | .pair _ _ _ t _ => t

def sites : Piece p → Finset Space
  | .keep X _ _ _ => X
  | .pair P _ _ _ _ => vertices P

def hasOld : Piece p → Finset Space → Prop
  | .keep X _ _ _, Y => X = Y
  | .pair P _ _ _ _, Y => ∃ i, original P i = Y

def enter : Piece p → Finset Space
  | .keep _ E _ _ => E
  | .pair P _ _ _ _ => {P 0,P 1,P 3}

def leave : Piece p → Finset Space
  | .keep _ _ F _ => F
  | .pair P _ _ _ _ => {P 0,P 2,P 3}

theorem mesh (B : Piece p) : HamiltonianMesh B.sites B.cells := by
  cases B with
  | keep X _ _ h => exact tetrahedral_input X h.full h.four
  | pair _ _ _ _ f => exact f.new

theorem estimate (B : Piece p) :
    1 + B.skipped ≤ B.size ∧ B.size ≤ 1 + 2 * B.skipped := by
  cases B with
  | keep => exact ⟨le_rfl,le_rfl⟩
  | pair P _ n t f =>
    have := f.size
    simp only [size,skipped]
    omega

theorem entry_face (B : Piece p) : B.enter.card = 3 ∧
    ∀ i : Fin B.size, i.val = 0 → B.enter ⊆ B.cells i := by
  cases B with
  | keep _ _ _ h => exact ⟨h.entry.1,fun _ _ => h.entry.2⟩
  | pair _ _ _ _ f => exact ⟨f.enter.three, fun i hi => (f.enter.after i).mpr hi⟩

theorem exit_face (B : Piece p) : B.leave.card = 3 ∧
    ∀ i : Fin B.size, i.val + 1 = B.size → B.leave ⊆ B.cells i := by
  cases B with
  | keep _ _ _ h => exact ⟨h.exit.1,fun _ _ => h.exit.2⟩
  | pair P _ n t f =>
    refine ⟨f.leave.three, ?_⟩
    intro i hi
    change i.val + 1 = n at hi
    exact (f.leave.after i).mpr (by omega)

theorem old_subset (B : Piece p) {X : Finset Space} (h : B.hasOld X) : X ⊆ B.sites := by
  cases B with
  | keep Y _ _ _ =>
    change Y = X at h
    exact h ▸ Finset.Subset.refl Y
  | pair P _ _ _ f =>
    obtain ⟨i,rfl⟩ := h
    exact (f.old.tetra i).2.1

theorem sites_subset (B : Piece p) {A : Finset Space}
    (h : ∀ X, B.hasOld X → X ⊆ A) : B.sites ⊆ A := by
  cases B with
  | keep X _ _ _ => exact h X rfl
  | pair P _ n t f =>
    obtain ⟨w,s,_⟩ := f.omissions
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    by_cases hi : i = 4
    · subst i
      exact h (original P 1) ⟨1,rfl⟩ (by simp [original])
    · apply h (original P 0) ⟨0,rfl⟩
      rw [original_cells]
      exact (cell_mem s.inj).mpr hi

/-- Distinct positions of the host order own disjoint lists of
original tetrahedra, with the usual face-to-face equalities. -/
def Apart (B C : Piece p) : Prop :=
  ∀ X, B.hasOld X → ∀ Y, C.hasOld Y → Fits X Y ∧ X ≠ Y

theorem Apart.symm {B C : Piece p} (h : Apart B C) : Apart C B := by
  intro Y hy X hx
  exact ⟨(h X hx Y hy).1.symm,(h X hx Y hy).2.symm⟩

private theorem keep_pair {X E F : Finset Space} (h : Retained p X E F)
    {P : Points} (apex : P 0 = p) {n : ℕ} {t : Fin n → Finset Space} (f : Exchange P t)
    (apart : Apart (.keep X E F h) (.pair P apex n t f)) (j : Fin n) :
    Fits X (t j) ∧ X ≠ t j := by
  have a (i : Fin 2) := apart X rfl (original P i) ⟨i,rfl⟩
  exact f.external ⟨h.four,h.full,apex.symm ▸ h.apex,fun i => (a i).2,fun i => (a i).1⟩ j

theorem Apart.cross {B C : Piece p} (h : Apart B C) (i : Fin B.size) (j : Fin C.size) :
    Fits (B.cells i) (C.cells j) ∧ B.cells i ≠ C.cells j := by
  cases B with
  | keep X E F a =>
    cases C with
    | keep Y G H b => exact h X rfl Y rfl
    | pair P eq _ _ f => exact keep_pair a eq f h j
  | pair P eq n t f =>
    cases C with
    | keep Y G H b =>
      have q := keep_pair b eq f h.symm i
      exact ⟨q.1.symm,q.2.symm⟩
    | pair Q eq' m u g =>
      have a (r s : Fin 2) := h (original P r) ⟨r,rfl⟩ (original Q s) ⟨s,rfl⟩
      exact f.simultaneous g (eq.trans eq'.symm) (fun r s => (a r s).2)
        (fun r s => (a r s).1) i j

private theorem triangle_exact {X Y F : Finset Space} (hx : X.card = 4) (hy : Y.card = 4)
    (ne : X ≠ Y) (three : F.card = 3) (left : F ⊆ X) (right : F ⊆ Y) :
    X ∩ Y = F := by
  have sub : F ⊆ X ∩ Y := Finset.subset_inter left right
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le sub
  by_contra big
  have eq : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  apply ne
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  rw [← eq]
  exact Finset.inter_subset_right

theorem Apart.seam {B C : Piece p} (h : Apart B C) (link : B.leave = C.enter)
    {i : Fin B.size} {j : Fin C.size} (last : i.val + 1 = B.size) (first : j.val = 0) :
    B.cells i ∩ C.cells j = B.leave := by
  exact triangle_exact (B.mesh.tetra i).1 (C.mesh.tetra j).1 (h.cross i j).2
    B.exit_face.1 (B.exit_face.2 i last) (link.symm ▸ C.entry_face.2 j first)

end Piece

variable {k : ℕ} {p : Space}

/-- The number of new tetrahedra is at least the original count
(number of hosts plus omissions) and at most that count plus the
number of omissions. -/
theorem count_bound (B : Fin k → Piece p) :
    k + (∑ i, (B i).skipped) ≤ (∑ i, (B i).size) ∧
    (∑ i, (B i).size) ≤ k + 2 * (∑ i, (B i).skipped) := by
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (B i).estimate.1)
    simpa [Finset.sum_add_distrib] using h
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (B i).estimate.2)
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using h

/-- Glue a nonempty host order. The assumptions on shared faces and
coverage concern the initial cone only. The links are the marked
exit and entry triangles of consecutive hosts. -/
theorem assemble (A : Finset Space) (B : Fin k → Piece p) (nonempty : 0 < k)
    (uses : ∀ i X, (B i).hasOld X → X ⊆ A)
    (fills : ∀ x ∈ convexHull ℝ (A : Set Space), ∃ i X, (B i).hasOld X ∧
      x ∈ convexHull ℝ (X : Set Space))
    (apart : ∀ i j, i ≠ j → (B i).Apart (B j))
    (link : ∀ i j : Fin k, i.val + 1 = j.val → (B i).leave = (B j).enter) :
    ∃ t : Fin (∑ i, (B i).size) → Finset Space, HamiltonianMesh A t ∧
      (∀ i j, i.val = 0 → j.val = 0 → (B i).enter ⊆ t j) ∧
      (∀ i j, i.val + 1 = k → j.val + 1 = (∑ h, (B h).size) → (B i).leave ⊆ t j) := by
  let d := fun i => (B i).size
  let e := Order.enumerate d
  let t := fun j => (B (e.symm j).1).cells (e.symm j).2
  have eval (x : Order.Index d) : t (e x) = (B x.1).cells x.2 :=
    congrArg (fun y : Order.Index d => (B y.1).cells y.2) (e.symm_apply_apply x)
  have positive (i : Fin k) : 0 < d i := (B i).mesh.nonempty
  have sites (i : Fin k) : (B i).sites ⊆ A := (B i).sites_subset (uses i)
  have subset (j) : t j ⊆ A := by
    obtain ⟨x,rfl⟩ := e.surjective j
    rw [eval]
    exact Finset.Subset.trans ((B x.1).mesh.tetra x.2).2.1 (sites _)
  refine ⟨t, ⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact lt_of_lt_of_le (Nat.add_pos_left nonempty _) (count_bound B).1
  · intro x y h
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective y
    rw [eval,eval] at h
    by_cases eq : i = j
    · subst j
      have same : a = b := (B i).mesh.distinct h
      rw [same]
    · exact ((apart i j eq).cross a b).2 h |>.elim
  · intro j
    have sub := subset j
    obtain ⟨x,rfl⟩ := e.surjective j
    rw [eval] at sub ⊢
    exact ⟨((B x.1).mesh.tetra x.2).1,sub,((B x.1).mesh.tetra x.2).2.2⟩
  · refine Set.Subset.antisymm (Set.iUnion_subset fun j =>
      convexHull_mono (Finset.coe_subset.mpr (subset j))) ?_
    intro x hx
    obtain ⟨i,X,hX,inX⟩ := fills x hx
    have inB := convexHull_mono (Finset.coe_subset.mpr ((B i).old_subset hX)) inX
    rw [← (B i).mesh.covers] at inB
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp inB
    exact Set.mem_iUnion.mpr ⟨e ⟨i,a⟩,by rw [eval]; exact ha⟩
  · intro x y
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective y
    rw [eval,eval]
    by_cases eq : i = j
    · subst j
      exact (B i).mesh.meets a b
    · exact ((apart i j eq).cross a b).1
  · intro a b h
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    rcases Order.consecutive d positive x y h with ⟨i,u,v,rfl,rfl,succ⟩ | ⟨succ,last,first⟩
    · rw [eval,eval]
      exact (B i).mesh.follows u v succ
    · have ne : x.1 ≠ y.1 := by omega
      rw [eval,eval,Finset.filter_mem_eq_inter,
        (apart _ _ ne).seam (link _ _ succ) last first,(B x.1).exit_face.1]
  · intro i j hi hj
    obtain ⟨x,rfl⟩ := e.surjective j
    obtain ⟨h1,h2⟩ := Order.first d positive x hj
    have eq : i = x.1 := Fin.ext (hi.trans h1.symm)
    rw [eval,eq]
    exact (B x.1).entry_face.2 x.2 h2
  · intro i j hi hj
    obtain ⟨x,rfl⟩ := e.surjective j
    obtain ⟨h1,h2⟩ := Order.last d positive x hj
    have eq : i = x.1 := Fin.ext (by omega)
    rw [eval,eq]
    exact (B x.1).exit_face.2 x.2 h2

end PolytopeGeometry.MarkedFlip
