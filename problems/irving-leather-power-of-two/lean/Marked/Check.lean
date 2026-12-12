import Data

namespace IrvingLeather.Eight
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def ids := List.range 8

/-- A lower XOR is better for a man, a higher XOR for a woman.
    We test the woman assigned to each j against each possible i. -/
def stable (p : List Nat) : Bool :=
  p.length == 8 && ids.all (fun w => p.contains w) &&
  ids.all fun i => ids.all fun j =>
    let w := p[j]!
    !((i ^^^ w) < (i ^^^ p[i]!) && (j ^^^ w) < (i ^^^ w))

theorem construction :
    rows.length = 268 ∧ rows.Nodup ∧ rows.all stable = true := by
  decide +kernel

/-- Arithmetic of a marked join at any number of units. -/
theorem markedBound (units x y mixed a b limit : Nat)
    (left : 2^units + x ≤ a) (right : 2^units + y ≤ b)
    (cap : a + b + mixed ≤ limit + 2^units) :
    2^units + x + y + mixed ≤ limit := by omega

theorem comparisons :
    tests.length = 59 ∧ tests.all (fun (_, _, _, upper, need) => upper < need) = true := by
  decide +kernel

theorem energyStep (x y : Nat) (h : x^2 ≤ y) : x^2 ≤ 3*y - 2*x^2 := by omega
#print axioms construction
#print axioms markedBound
#print axioms comparisons
#print axioms energyStep
end IrvingLeather.Eight
