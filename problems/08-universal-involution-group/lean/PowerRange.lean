import PowerDomain

namespace UniversalInvolutionGroup.PC.Power

/-- A range check has a fixed chunk size and a consecutive block of
subchecks, keeping kernel reduction of each subcheck independent. -/
def segment (f : Nat → Bool) (n s b : Nat) : Bool :=
  (List.range (min s (n - b*s))).all (fun i => f (i + b*s))

theorem segments_sound {f : Nat → Bool} {n s m : Nat} (positive : 0 < s)
    (bound : n ≤ m * s)
    (tests : (List.range m).all (segment f n s) = true) : ∀ i < n, f i = true := by
  intro i hi
  have h : i / s < m := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_lt_of_le hi bound)
  have j := List.all_eq_true.mp tests (i/s) (List.mem_range.mpr h)
  have offset := Nat.mod_add_div i s
  rw [Nat.mul_comm s (i/s)] at offset
  have rem : i % s < min s (n - i / s * s) := by
    have lt := Nat.mod_lt i positive
    omega
  have e := List.all_eq_true.mp j (i%s) (List.mem_range.mpr rem)
  simpa only [offset] using e

end UniversalInvolutionGroup.PC.Power
