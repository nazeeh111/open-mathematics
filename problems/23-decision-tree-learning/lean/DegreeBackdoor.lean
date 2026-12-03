import Lean

namespace DegreeBackdoor

/-- Splitting a direction into two steps, with the second based at the
intermediate point. Holds also after taking the other differences. -/
theorem telescope (f0 f1 f2 : Bool) :
    (f0 ^^ f2) = ((f0 ^^ f1) ^^ (f1 ^^ f2)) := by
  cases f0 <;> cases f1 <;> cases f2 <;> decide

/-- At most half of the scaled mass of a compatible leaf survives,
when at least one independently sampled queried bit must match. -/
theorem compatible (fixedBits : Nat) (hit : 1 ≤ fixedBits) :
    2 ≤ 2^fixedBits := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hit
  simpa using h

/-- Integer version of the implication used to count lightly pinned groups. -/
theorem goodGroups (total bad : Nat) (hb : 2*bad ≤ total) :
    total ≤ 2*(total-bad) := by omega

/-- Conditional sign prediction lower bound: when p≥1/2 and p≤u,
u(1-p)≥p(1-u). Scaled by a common positive denominator. -/
theorem leafRisk (p u den : Nat) (le : p ≤ u) :
    p*(den-u) ≤ u*(den-p) := by
  have h := Nat.mul_le_mul_right den le
  have hp := Nat.mul_sub p den u
  have hu := Nat.mul_sub u den p
  rw [Nat.mul_comm u p] at hu
  omega

end DegreeBackdoor

namespace DegreeBackdoor.FourBit

/-- The four-bit example uses little-endian truth-table indexing. -/
def label (x : Nat) : Bool := (1662 : Nat).testBit x

def bits (m : Nat) := (List.range 4).filter (fun i => m.testBit i)

def submasks (m : Nat) := (List.range 16).filter (fun s => (s &&& m) == s)

def coeff (base s : Nat) : Bool :=
  (submasks s).foldl (fun v x => v ^^ label (base ||| x)) false

def leading (base free : Nat) : Nat := Id.run do
  let terms := (submasks free).filter (coeff base)
  let d := terms.foldl (fun v s => max v (bits s).length) 0
  return terms.foldl (fun m s => if (bits s).length == d then m ||| s else m) 0

def optimum (restricted : Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | d+1, base, free =>
    if (submasks free).all (fun x => label (base ||| x) == label base) then 1
    else
      let eligible := if restricted then leading base free else free
      (bits eligible).foldl (fun v i =>
        let bit := 2^i
        min v (optimum restricted d base (free-bit) +
               optimum restricted d (base+bit) (free-bit))) 17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem rootAndCosts :
    leading 0 15 = 11 ∧ optimum false 4 0 15 = 9 ∧ optimum true 4 0 15 = 10 := by
  decide

end DegreeBackdoor.FourBit
