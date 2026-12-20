import Direct.AnchorDemand
import Direct.AnchorSearch

/-! A successful adaptive run needs at least the requested number of new pins. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I]

def sound (t : DT I) (a y : Input I) (d : ℕ) :=
  (search a t d).run y = true → demand t a y ((search a t d).tested y) d

omit [DecidableEq I] in
theorem reverse_node (i : I) (b : Bool) (l r : DT I) :
    orient i b l r = orient i (!b) r l := by cases b <;> rfl

theorem succeed {i : I} {l r : DT I} {a y : Input I} {d : ℕ}
    (il : i ∉ footprint l) (ir : i ∉ footprint r)
    (sep : Disjoint (footprint l) (footprint r))
    (zero : (∃ x, l.run x = true) → canFail r)
    (sl : sound l a y (d-1)) (sr : sound r a y d) :
    sound (orient i (a i) l r) a y d := by
  let A := search a l (d-1)
  let B := search a r d
  have subA : A.tested y ⊆ footprint l := (tested_sub _ _).trans (search_space _ _ _)
  have subB : B.tested y ⊆ footprint r := (tested_sub _ _).trans (search_space _ _ _)
  unfold sound
  rw [search_rule,attempt,retry_run,retry_tests]
  change (A.run y || (UniformBarrier.Tree.ask i (.leaf false) B).run y) = true →
    demand (orient i (a i) l r) a y (if A.run y then A.tested y else A.tested y ∪
      (UniformBarrier.Tree.ask i (.leaf false) B).tested y) d
  intro good
  cases k : A.run y
  · have pin : y i = true ∧ B.run y = true := by
      cases e : y i <;> simp [k,UniformBarrier.Tree.run,e] at good ⊢
      exact good
    let E := A.tested y ∪ insert i (B.tested y)
    have eq : ∀ j ∈ footprint r, j ∈ E ↔ j ∈ B.tested y := by
      intro j hj
      have miss : j ∉ A.tested y := fun m => disjoint_left.mp sep (subA m) hj
      have ne : j ≠ i := fun e => ir (e ▸ hj)
      simp [E,miss,ne]
    have bit : atZero a y E i = !(a i) := by simp [atZero,E,pin.1]
    have b : demand (orient i (!(a i)) r l) a y E d :=
      inherit_cost (keep (sr pin.2) eq) bit ir
    rw [reverse_node i (a i) l r]
    simpa only [UniformBarrier.Tree.tested,k,Bool.false_eq_true,if_false,pin.1,if_true]
      using b
  simpa only [k,if_true] using
    unobserved (sl k) subA il ir sep (zero ⟨_,(sl k).1⟩)

theorem wins (t : DT I) (a y : Input I) (d : ℕ) (h : privateBits t) (z : zeros t) :
    sound t a y d := by
  induction t generalizing d with
  | leaf b =>
    simp only [sound,search,UniformBarrier.Tree.run,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨rfl,rfl⟩
    exact ⟨rfl,fun _ _ => Nat.zero_le _⟩
  | ask i l r hl hr =>
    rw [privateBits] at h
    rw [zeros] at z
    obtain ⟨il,ir,sep,pl,pr⟩ := h
    obtain ⟨zl,zr,left,right⟩ := z
    cases e : a i
    · have q := succeed (a := a) (y := y) (d := d)
        il ir sep left (hl _ pl zl) (hr _ pr zr)
      rw [e] at q
      exact q
    have q := succeed (a := a) (y := y) (d := d)
      ir il sep.symm right (hr _ pr zr) (hl _ pl zl)
    rw [e] at q
    exact q

end Hunt

end Direct.Anchor
