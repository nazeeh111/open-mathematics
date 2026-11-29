import Std

namespace Ribbon

def bit (n i : Nat) : Nat := n / (2^i) % 2

def xor9 (a b : Nat) : Nat := ((List.range 9).map fun i =>
  ((bit a i + bit b i) % 2) * 2^i).sum

/-- Long division clears each leading bit from degree eight downward.
The divisors supplied below have degrees one through four. -/
def remainder (r d : Nat) : Nat :=
  let deg := if d ≥ 16 then 4 else if d ≥ 8 then 3 else if d ≥ 4 then 2 else 1
  (List.range 9).reverse.foldl (fun a i =>
    if i ≥ deg && bit a i == 1 then xor9 a (d * 2^(i-deg)) else a) r

/-- Mask 313 encodes 1+t³+t⁴+t⁵+t⁸. The range 2,...,31 consists of
all monic nonconstant binary polynomials of degree at most four. -/
theorem smallDivisorCheck : ∀ i : Fin 30, remainder 313 (i.val+2) ≠ 0 := by decide +kernel

end Ribbon
