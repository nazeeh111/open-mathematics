import Direct.RepeatPivot

/-!
# Cylinder discrepancy for two evaluations of an ordinary tree

The sample is an indexed family of words. All errors are integers in units
of one over (sample size times cube size). The two tree traversals may pin
different bits. Taking both traversals into account costs the product of
their leaf counts, even if the inputs to the traversals are correlated.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    {Q : J → Input I} {e d : ℕ} {A B C : Finset (Input I)} {S : Finset I}

/-- Two-sided discrepancy, with both denominators cleared. -/
def Close (Q : J → Input I) (e : ℕ) (A : Finset (Input I)) : Prop :=
  hits Q A * Fintype.card (Input I) ≤ A.card * Fintype.card J + e ∧
  A.card * Fintype.card J ≤ hits Q A * Fintype.card (Input I) + e

/-- Only cylinder events are tested. The empty cell is allowed. -/
def Accurate (Q : J → Input I) (e : ℕ) : Prop :=
  ∀ (A : Finset (Input I)) (S : Finset I), Cell A S → Close Q e A

theorem face_cell (S : Finset I) (a : Input I) : Cell (face S a) S := by
  intro x hx y
  have h := (mem_filter.mp hx).2
  simp only [face,mem_filter,mem_univ,true_and]
  exact ⟨fun k j hj => (k j hj).trans (h j hj).symm,
    fun k j hj => (k j hj).trans (h j hj)⟩

omit [DecidableEq I] in
theorem hits_union (Q : J → Input I) (dis : Disjoint A B) :
    hits Q (A ∪ B) = hits Q A + hits Q B := by
  have eq : (univ.filter fun j => Q j ∈ A ∪ B) =
      (univ.filter fun j => Q j ∈ A) ∪ (univ.filter fun j => Q j ∈ B) := by
    ext j
    simp
  unfold hits
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp dis (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem Close.union (ha : Close Q e A) (hb : Close Q d B) (dis : Disjoint A B) :
    Close Q (e+d) (A ∪ B) := by
  unfold Close
  rw [hits_union Q dis,card_union_of_disjoint dis,Nat.add_mul,Nat.add_mul]
  exact ⟨(Nat.add_le_add ha.1 hb.1).trans_eq (by ac_rfl),
    (Nat.add_le_add ha.2 hb.2).trans_eq (by ac_rfl)⟩

theorem Close.split (test : Input I → Bool) (lo hi : Input I → Prop)
    (left : Close Q e ((C.filter fun x => test x = false).filter lo))
    (right : Close Q d ((C.filter fun x => test x = true).filter hi)) :
    Close Q (e+d) (C.filter fun x => if test x then hi x else lo x) := by
  have eq : (C.filter fun x => if test x then hi x else lo x) =
      ((C.filter fun x => test x = false).filter lo) ∪
      ((C.filter fun x => test x = true).filter hi) := by
    ext x
    cases h : test x <;> simp [h]
  rw [eq]
  apply left.union right
  refine disjoint_left.mpr fun x hl hr => ?_
  have l : test x = false := (mem_filter.mp (mem_filter.mp hl).1).2
  have r : test x = true := (mem_filter.mp (mem_filter.mp hr).1).2
  simp [l] at r

/-- Every coordinate is either copied unchanged or fixed. -/
def Pinning (g : Input I → Input I) : Prop :=
  ∀ i, (∀ x, g x i = x i) ∨ ∃ b, ∀ x, g x i = b

variable {g k : Input I → Input I}

omit [Fintype I] in
theorem Pinning.branch (h : Pinning g) (hc : Cell C S) (i : I) (b : Bool) :
    ∃ T, Cell (C.filter fun x => g x i = b) T := by
  rcases h i with same | ⟨v,fixed⟩
  · refine ⟨insert i S,?_⟩
    simpa only [same] using hc.branch i b
  refine ⟨S,?_⟩
  by_cases eq : v = b
  · simpa [fixed,eq] using hc
  simp [Cell,fixed,eq]

omit [Fintype I] in
theorem Pinning.endpoint (h : Pinning g) (i : I) (b : Bool) :
    Pinning (fun x => Pivot.endpoint i b (g x)) := by
  intro j
  by_cases eq : j = i
  · exact Or.inr ⟨b,fun _ => if_pos eq⟩
  simpa only [Pivot.endpoint,if_neg eq] using h j

omit [Fintype I] in
theorem overwrite_pinning (S : Finset I) (p : S → Bool) :
    Pinning (fun x => overwrite S x p) := by
  intro j
  by_cases hj : j ∈ S
  · exact Or.inr ⟨p ⟨j,hj⟩,fun _ => dif_pos hj⟩
  exact Or.inl fun _ => dif_neg hj

/-- Use the same decision procedure for a predicate before and after
substituting a tree evaluation for its Boolean argument. -/
def portion (A : Finset (Input I)) (P : Input I → Prop) := A.filter P

/-- Lift either of two events through a tree, using the tree's label
to select which event to test. This can be applied twice. -/
theorem tree_close (t : UniformBarrier.Tree I) (hg : Pinning g) (F : Bool → Input I → Prop)
    (base : ∀ b A T, Cell A T → Close Q e (portion A (F b))) :
    ∀ C S, Cell C S →
      Close Q (t.leaves*e) (portion C fun x => F (t.run (g x)) x) := by
  unfold portion at *
  induction t with
  | leaf b =>
    intro C S hc
    simpa [UniformBarrier.Tree.leaves,UniformBarrier.Tree.run] using base b C S hc
  | ask i l r il ir =>
    intro C S hc
    obtain ⟨L,hL⟩ := hg.branch hc i false
    obtain ⟨R,hR⟩ := hg.branch hc i true
    have eq : (C.filter fun x => F ((UniformBarrier.Tree.ask i l r).run (g x)) x) =
        (C.filter fun x => if g x i then F (r.run (g x)) x else F (l.run (g x)) x) := by
      ext x
      cases h : g x i <;> simp [UniformBarrier.Tree.run,h]
    rw [UniformBarrier.Tree.leaves,Nat.add_mul,eq]
    exact Close.split (fun x => g x i) _ _ (il _ L hL) (ir _ R hR)

/-- Disagreement of two trees after arbitrary fixed substitutions. -/
theorem Accurate.compare (acc : Accurate Q e) (t u : UniformBarrier.Tree I)
    (hg : Pinning g) (hk : Pinning k) (hc : Cell C S) :
    Close Q (t.leaves*u.leaves*e) (portion C fun x => t.run (g x) ≠ u.run (k x)) := by
  rw [Nat.mul_assoc]
  refine tree_close t hg (fun b x => b ≠ u.run (k x)) ?_ C S hc
  intro b A T ha
  refine tree_close u hk (fun c _ => b ≠ c) ?_ A T ha
  intro c B U hb
  by_cases eq : b = c
  · exact acc _ U (by simp [portion,Cell,eq])
  simpa [portion,eq] using acc B U hb

/-- Applying the comparison to opposite endpoints of one edge. -/
theorem Accurate.pivotal (acc : Accurate Q e) (t : UniformBarrier.Tree I) (i : I)
    (hg : Pinning g) (hc : Cell C S) :
    Close Q (t.leaves^2*e) (C.filter fun x => g x ∈ pivots t.run i) := by
  have eq : (C.filter fun x => g x ∈ pivots t.run i) =
      (portion C fun x => t.run (endpoint i false (g x)) ≠ t.run (endpoint i true (g x))) := by
    ext x
    simp [portion,pivots]
  rw [eq,pow_two]
  exact acc.compare t t (hg.endpoint i false) (hg.endpoint i true) hc

theorem Accurate.slice (acc : Accurate Q e) (t : UniformBarrier.Tree I) (i : I)
    (S : Finset I) (a : Input I) (p : S → Bool) :
    Close Q (t.leaves^2*e) (Pivot.slice S a (pivots t.run i) p) :=
  acc.pivotal t i (overwrite_pinning S p) (face_cell S a)

theorem Accurate.reached (acc : Accurate Q e) (t : UniformBarrier.Tree I) (i : I)
    (S : Finset I) (a : Input I) :
    Close Q (t.leaves^2*e) (face S a ∩ pivots t.run i) := by
  have eq : face S a ∩ pivots t.run i =
      ((face S a).filter fun x => id x ∈ pivots t.run i) := by
    ext x
    simp
  rw [eq]
  exact acc.pivotal t i (g := id) (fun _ => Or.inl fun _ => rfl) (face_cell S a)

end Direct.Repetition.Pivot
