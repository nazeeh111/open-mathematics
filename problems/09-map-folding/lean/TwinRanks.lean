import Road

/-! Replace each wall by two consecutive ranks. The inner copy of a
column is its positive visit. Alternating offsets nest the parallel
copies of an old hinge. -/
namespace Morgan.Bank.Road
open Arches

def twin (w : Nat) (p b : Bool) := 2*w + if p=b then 1 else 0

theorem between (w : Nat) (p b : Bool) : 2*w ≤ twin w p b ∧ twin w p b ≤ 2*w+1 := by
  unfold twin
  split <;> omega

variable {x y z w : Nat} {p q a b : Bool}

theorem twin_lt (n : x ≠ y) : twin x p a < twin y q b ↔ x<y := by
  have := between x p a
  have := between y q b
  omega

theorem twin_eq (e : twin x p a = twin y q b) : x = y := by
  have := between x p a
  have := between y q b
  omega

theorem twin_ne (x : Nat) (p b : Bool) : twin x p b ≠ twin x (!p) b := by
  unfold twin; cases p <;> cases b <;> simp

theorem side_twin (x y : Nat) (p : Bool) :
    2*min x y ≤ min (twin x p false) (twin y p true) ∧
    min (twin x p false) (twin y p true) ≤ 2*min x y+1 ∧
    2*max x y ≤ max (twin x p false) (twin y p true) ∧
    max (twin x p false) (twin y p true) ≤ 2*max x y+1 := by
  have := between x p false
  have := between y p true
  omega

theorem inner_copy (n : x ≠ y) (e : p = decide (y<x)) :
    min (twin x (!p) false) (twin y (!p) true) < min (twin x p false) (twin y p true) ∧
    max (twin x p false) (twin y p true) < max (twin x (!p) false) (twin y (!p) true) := by
  subst p
  rcases Nat.lt_or_gt_of_ne n with l|l <;> simp [twin,l,show y<x ↔ ¬ x<y by omega] <;> omega

theorem twin_apart (u : Apart x y z w)
    (f : x ≠ z) (g : x ≠ w) (k : y ≠ z) (m : y ≠ w)
    (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : Bool) :
    Apart (twin x u₁ v₁) (twin y u₂ v₂) (twin z u₃ v₃) (twin w u₄ v₄) := by
  simp only [Apart,inside,twin_lt f,twin_lt g,twin_lt k,twin_lt m,twin_lt f.symm,
    twin_lt g.symm,twin_lt k.symm,twin_lt m.symm]
  exact u

theorem double_wall (_n : x ≠ y) (p : Bool) :
    Apart (twin x p false) (twin y p true) (twin x (!p) false) (twin y (!p) true) := by
  cases p <;> simp [Apart,inside,twin] <;> omega

theorem double_edge (_n : x ≠ y) (p a : Bool) :
    Apart (twin x p a) (twin y (!p) a) (twin y p a) (twin x (!p) a) := by
  cases p <;> cases a <;> simp [Apart,inside,twin] <;> omega

theorem end_edge (x y z : Nat) (p u v a b c : Bool) :
    Apart (twin x p a) (twin x (!p) a) (twin y u b) (twin z v c) := by
  have := between x p a
  have := between x (!p) a
  unfold Apart inside
  omega

theorem apart_flip (h : Apart x y z w) : Apart y x z w := by
  unfold Apart inside at *
  omega

theorem apart_flip₂ (h : Apart x y z w) : Apart x y w z := h.symm

end Morgan.Bank.Road
