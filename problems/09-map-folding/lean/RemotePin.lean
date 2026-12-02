import Std

/-!
The rank-order obstruction from a chain of regular column boundaries
between two opposite seam pins. The statements concern the crease rank
inequalities and same-page alternation, independently of geometry.
-/

namespace MapFolding.RemotePin

structure Ranks where
  a : Nat → Nat
  b : Nat → Nat
  c : Nat → Nat
  outerDistinct : ∀ column, a column ≠ c column

def Alternates (a b c d : Nat) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

/-- The regular longitudinal outer edges point from even to odd.
The four seam comparisons and the middle longitudinal comparison
place both even outer cells below both odd outer cells. -/
def Regular (r : Ranks) (even odd : Nat) : Prop :=
  r.a even < r.b even ∧ r.c even < r.b even ∧ r.b even < r.b odd ∧
  r.b odd < r.a odd ∧ r.b odd < r.c odd ∧
  ¬ Alternates (r.a even) (r.a odd) (r.c even) (r.c odd)

/-- The two outer hinges reverse their endpoint order to avoid crossing. -/
theorem regular_reverses_outer (r : Ranks) {e o : Nat} (regular : Regular r e o) :
    r.a e < r.c e ↔ r.c o < r.a o := by
  obtain ⟨ae, ce, middle, ao, co, separated⟩ := regular
  have evenDistinct := r.outerDistinct e
  have oddDistinct := r.outerDistinct o
  unfold Alternates at separated
  omega

def normalized (r : Ranks) (column : Nat) : Prop :=
  if column % 2 = 0 then r.a column < r.c column else r.c column < r.a column

/-- Check a consecutive boundary in the original column numbering. -/
def RegularAt (r : Ranks) (column : Nat) : Prop :=
  if column % 2 = 0 then Regular r column (column+1)
  else Regular r (column+1) column

theorem regular_preserves_normalized (r : Ranks) (column : Nat)
    (regular : RegularAt r column) : normalized r column ↔ normalized r (column+1) := by
  by_cases even : column % 2 = 0
  · have oddNext : ¬ (column+1) % 2 = 0 := by omega
    have localRule : Regular r column (column+1) := by simpa [RegularAt, even] using regular
    simpa [normalized, even, oddNext] using regular_reverses_outer r localRule
  · have evenNext : (column+1) % 2 = 0 := by omega
    have localRule : Regular r (column+1) column := by simpa [RegularAt, even] using regular
    simpa [normalized, even, evenNext] using (regular_reverses_outer r localRule).symm

/-- All columns along any run of regular boundaries carry the same bit. -/
theorem regular_run_constant (r : Ranks) (start distance : Nat)
    (run : ∀ offset, offset < distance → RegularAt r (start+offset)) :
    normalized r start ↔ normalized r (start+distance) := by
  induction distance with
  | zero => simp
  | succ d ih =>
    have early := ih (fun i within => run i (by omega))
    have last := regular_preserves_normalized r (start+d) (run d (by omega))
    exact early.trans last

def RightPin (r : Ranks) (pen : Nat) : Prop :=
  r.b pen < r.c pen ∧ r.c pen < r.c (pen+1) ∧
    r.c (pen+1) < r.b (pen+1) ∧ r.b (pen+1) < r.a (pen+1) ∧
    r.a (pen+1) < r.a pen

/-- Reflection and interchange of the outer rows put the other pin
between columns 0 and 1. -/
def LeftPin (r : Ranks) : Prop :=
  r.b 1 < r.a 1 ∧ r.a 1 < r.a 0 ∧ r.a 0 < r.b 0 ∧ r.b 0 < r.c 0 ∧ r.c 0 < r.c 1

private def reflectSwap (r : Ranks) (last : Nat) : Ranks where
  a := fun i => r.c (last-i)
  b := fun i => r.b (last-i)
  c := fun i => r.a (last-i)
  outerDistinct := fun i => Ne.symm (r.outerDistinct (last-i))

theorem left_pin_as_reflected_right_pin (r : Ranks) :
    LeftPin r ↔ RightPin (reflectSwap r 1) 0 := by
  simp [LeftPin, RightPin, reflectSwap]

theorem right_pin_forces (r : Ranks) {pen : Nat} (odd : pen % 2 = 1)
    (pin : RightPin r pen) : normalized r pen := by
  have value : r.c pen < r.a pen := by
    unfold RightPin at pin
    omega
  simpa [normalized, odd] using value

theorem left_pin_forces_opposite (r : Ranks) (pin : LeftPin r) : ¬ normalized r 1 := by
  have value : r.a 1 < r.c 1 := by
    unfold LeftPin at pin
    omega
  simp [normalized]
  omega

/-- With odd penultimate column 2m+1, the two pins contradict each
other across any regular run from column 1 to that column. -/
theorem remote_pins_contradict (r : Ranks) (m : Nat)
    (left : LeftPin r) (right : RightPin r (2*m+1))
    (regular : ∀ offset, offset < 2*m → RegularAt r (1+offset)) : False := by
  have same := regular_run_constant r 1 (2*m) regular
  have pos : normalized r (2*m+1) := right_pin_forces r (by omega) right
  have atStart : normalized r 1 := same.mpr (by simpa [Nat.add_comm] using pos)
  exact left_pin_forces_opposite r left atStart

/-! The obstruction for a same-type pin run bracketed by ordinary columns. -/

structure Interval where
  low : Nat
  high : Nat
  ordered : low < high

def Contains (outer inner : Interval) : Prop :=
  outer.low < inner.low ∧ inner.high < outer.high

/-- Two nonalternating intervals that both strictly enclose an intervening
pin interval must be strictly nested when their endpoints are distinct. -/
theorem comparable_nesting (left right pin : Interval)
    (leftInside : Contains left pin) (rightInside : Contains right pin)
    (distinctLow : left.low ≠ right.low) (distinctHigh : left.high ≠ right.high)
    (noncrossing : ¬ Alternates left.low left.high right.low right.high) :
    Contains left right ∨ Contains right left := by
  have pinOrder := pin.ordered
  unfold Contains at leftInside rightInside ⊢
  unfold Alternates at noncrossing
  omega

/-- A change from downward to upward nesting must contain an immediate
valley. Edges of the interval sequence are indexed from zero. -/
theorem nesting_valley (odd : Nat → Interval) (last : Nat)
    (positive : 0 < last)
    (comparable : ∀ i, i < last → Contains (odd i) (odd (i+1)) ∨ Contains (odd (i+1)) (odd i))
    (firstDown : Contains (odd 0) (odd 1))
    (lastUp : Contains (odd last) (odd (last-1))) :
    ∃ j, j+1 < last ∧ Contains (odd j) (odd (j+1)) ∧ Contains (odd (j+2)) (odd (j+1)) := by
  classical
  by_cases valley : ∃ j, j+1 < last ∧
      Contains (odd j) (odd (j+1)) ∧ Contains (odd (j+2)) (odd (j+1))
  · exact valley
  · have allDown : ∀ j, j < last → Contains (odd j) (odd (j+1)) := by
      intro j
      induction j with
      | zero => intro _; exact firstDown
      | succ j ih =>
        intro within
        rcases comparable (j+1) within with down | up
        · exact down
        · exact False.elim (valley ⟨j, within, ih (by omega), up⟩)
    have down := allDown (last-1) (by omega)
    have after : last-1+1 = last := by omega
    rw [after] at down
    unfold Contains at down lastUp
    omega

/-- The two pages at a valley require opposite orders on the two pin
middle ranks Y and W. Their distinctness makes those orders incompatible. -/
theorem valley_pages_contradict {x z v y w : Nat}
    (leftBelow : x < z) (rightBelow : v < z) (pin₁ : z < y) (pin₂ : z < w)
    (pinsDistinct : y ≠ w)
    (page₁ : ¬ Alternates x y z w) (page₂ : ¬ Alternates z y v w) : False := by
  unfold Alternates at page₁ page₂
  omega

/-- A run of same-type pins cannot satisfy the given opposite bracket
comparisons and the three families of same-page nonalternation tests.
Pin i is between odd intervals i and i+1. -/
theorem bracketed_pins_contradict (odd pin : Nat → Interval) (last : Nat)
    (positive : 0 < last)
    (leftInside : ∀ i, i < last → Contains (odd i) (pin i))
    (rightInside : ∀ i, i < last → Contains (odd (i+1)) (pin i))
    (lowDistinct : ∀ i, i < last → (odd i).low ≠ (odd (i+1)).low)
    (highDistinct : ∀ i, i < last → (odd i).high ≠ (odd (i+1)).high)
    (oddRungs : ∀ i, i < last → ¬ Alternates (odd i).low (odd i).high
      (odd (i+1)).low (odd (i+1)).high)
    (firstDown : Contains (odd 0) (odd 1))
    (lastUp : Contains (odd last) (odd (last-1)))
    (pinDistinct : ∀ j, j+1 < last → (pin j).low ≠ (pin (j+1)).low)
    (firstPage : ∀ j, j+1 < last →
      ¬ Alternates (odd j).low (pin j).low (odd (j+1)).low (pin (j+1)).low)
    (secondPage : ∀ j, j+1 < last →
      ¬ Alternates (odd (j+1)).low (pin j).low (odd (j+2)).low (pin (j+1)).low) : False := by
  have comparable (i : Nat) (within : i < last) :
      Contains (odd i) (odd (i+1)) ∨ Contains (odd (i+1)) (odd i) :=
    comparable_nesting (odd i) (odd (i+1)) (pin i)
      (leftInside i within) (rightInside i within)
      (lowDistinct i within) (highDistinct i within) (oddRungs i within)
  obtain ⟨j, within, down, up⟩ := nesting_valley odd last positive comparable firstDown lastUp
  exact valley_pages_contradict down.1 up.1 (rightInside j (by omega)).1
    (leftInside (j+1) within).1 (pinDistinct j within) (firstPage j within) (secondPage j within)

end MapFolding.RemotePin
