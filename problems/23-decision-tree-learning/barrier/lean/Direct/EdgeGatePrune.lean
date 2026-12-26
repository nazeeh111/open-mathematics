import Direct.EdgeGateTags

/-! Count the retained zero leaves on pruned comparison trees. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {I J : Type} [DecidableEq I] {tag : I → J} {f : Fb I} {v r k : ℕ}

/-- A pruned comparison. On a split with exactly one live child
we may count the other leaf only on a terminal block probe. -/
inductive Counted (tag : I → J) : Fb I → ℕ → ℕ → Prop
  | last {f : Fb I} (p : live f) (i : I) (b : Bool)
      (l : atBit f i false = flat b) (h : atBit f i true = flat (!b)) :
      Counted tag f 1 1
  | skip {f : Fb I} (p : live f) (i : I) (b a : Bool) {v r}
      (l : atBit f i b = flat a) (h : Counted tag (atBit f i (!b)) v r) :
      Counted tag f v r
  | exit {f : Fb I} (p : live f) (i : I) (b : Bool) {v r}
      (l : atBit f i b = flat false) (g : gone tag (atBit f i (!b)) (tag i))
      (h : Counted tag (atBit f i (!b)) v r) :
      Counted tag f v (r+1)
  | fork {f : Fb I} (p : live f) (i : I) {u v r s}
      (l : Counted tag (atBit f i false) u r) (h : Counted tag (atBit f i true) v s) :
      Counted tag f (u+v) (r+s)

theorem Counted.positive (t : Counted tag f v r) : 1 ≤ v := by
  induction t with
  | last => exact le_rfl
  | skip _ _ _ _ _ _ h => exact h
  | exit _ _ _ _ _ _ h => exact h
  | fork => omega

theorem Counted.comparator (t : Counted tag f v r) : Ch f v := by
  induction t with
  | @last f _ i b l h =>
    exact Ch.ask i (l.symm ▸ Ch.leaf b : Ch (atBit f i false) 0)
      (h.symm ▸ Ch.leaf (!b) : Ch (atBit f i true) 0)
  | @skip f p i b a v r l h ih =>
    have u : Ch (atBit f i b) 0 := l.symm ▸ Ch.leaf a
    cases b
    · simpa [max_eq_right h.positive] using Ch.ask i u ih
    simpa [max_eq_right h.positive] using Ch.ask i ih u
  | @exit f p i b v r l g h ih =>
    have u : Ch (atBit f i b) 0 := l.symm ▸ Ch.leaf false
    cases b
    · simpa [max_eq_right h.positive] using Ch.ask i u ih
    simpa [max_eq_right h.positive] using Ch.ask i ih u
  | @fork f p i u v r s l h a b =>
    have z : 1 ≤ u+v := le_trans l.positive (Nat.le_add_right ..)
    simpa only [max_eq_right z] using Ch.ask i a b

theorem Counted.bound [DecidableEq J] (t : Counted tag f v r)
    (d : thin tag f k) : r ≤ k*v := by
  induction t generalizing k with
  | last p => simpa using d.positive p
  | skip _ i b _ _ _ h => exact h (d.pin i (!b))
  | @exit f p i b v r l g t h =>
    have a := h (d.spend l g)
    have w := d.positive p
    have x := t.positive
    rw [Nat.sub_mul, one_mul] at a
    have : v ≤ k*v := by simpa using Nat.mul_le_mul_right v w
    omega
  | fork _ i _ _ l h =>
    rw [mul_add]; exact Nat.add_le_add (l (d.pin i false)) (h (d.pin i true))

end Direct.GraphGate
