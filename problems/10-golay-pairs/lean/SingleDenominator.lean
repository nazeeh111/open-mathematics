import Std

namespace GolayDenominator

private theorem square_bound (x : Nat) (h : x * x ≤ 130) : x < 12 := by
  by_cases hx : x < 12
  · exact hx
  · have hl : 12 ≤ x := by omega
    have h' := Nat.mul_le_mul hl hl
    omega

/-- Check the remaining interval after bounding the denominator and numerator
by their squared norm. The modulus condition is necessary on any foreign
odd prime factor. Nondivisibility by 3 excludes the composite candidate 9. -/
private theorem small_norm :
    ∀ d t r : Fin 12,
      0 < d.val → 0 < t.val → 1 < r.val → r.val % 4 = 1 → 0 < r.val % 3 → r.val ∣ d.val →
      d.val * d.val + t.val * t.val ∣ 130 →
      d.val = 5 ∧ t.val = 1 := by decide

/-- For odd part 65, a primitive exceptional stage whose norm numerator
divides 130 and whose denominator contains a factor congruent to 1 modulo 4 and coprime to 3
has reduced parameter of magnitude 1/5. The norm-divisibility and
denominator-factor conditions are hypotheses from the rational gate analysis. -/
theorem single_foreign_denominator (d t r : Nat)
    (hd : 0 < d) (ht : 0 < t) (hr : 1 < r) (hrmod : r % 4 = 1)
    (hr3 : r % 3 ≠ 0) (hrd : r ∣ d) (hnorm : d * d + t * t ∣ 130) :
    d = 5 ∧ t = 1 := by
  have normBound := Nat.le_of_dvd (show 0 < 130 by decide) hnorm
  have db : d < 12 := square_bound d (by omega)
  have tb : t < 12 := square_bound t (by omega)
  have rb : r < 12 := Nat.lt_of_le_of_lt (Nat.le_of_dvd hd hrd) db
  exact small_norm ⟨d, db⟩ ⟨t, tb⟩ ⟨r, rb⟩ hd ht hr hrmod (Nat.pos_of_ne_zero hr3) hrd hnorm

private theorem small_dyadic_norm :
    ∀ b : Fin 4, ∀ t : Fin 12,
      0 < b.val → 0 < t.val → t.val < 2 ^ b.val →
      ((2 ^ b.val) * (2 ^ b.val) + t.val * t.val) ∣ 125 →
      (b.val = 1 ∧ t.val = 1) ∨ (b.val = 2 ∧ t.val = 3) := by decide

/-- The dyadic endpoint candidates with reduced parameter of magnitude
strictly below one and primitive norm numerator dividing 125. -/
theorem dyadic_endpoint_norm (b t : Nat) (hb : 0 < b) (ht : 0 < t)
    (hsmall : t < 2 ^ b)
    (hnorm : ((2 ^ b) * (2 ^ b) + t * t) ∣ 125) :
    (b = 1 ∧ t = 1) ∨ (b = 2 ∧ t = 3) := by
  have bound := Nat.le_of_dvd (show 0 < 125 by decide) hnorm
  have hb' : b < 4 := by
    by_cases h : b < 4
    · exact h
    · have hd : 2 ^ b < 12 := square_bound (2 ^ b) (by omega)
      have hpow := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ b by omega)
      omega
  have ht' : t < 12 := square_bound t (by omega)
  exact small_dyadic_norm ⟨b, hb'⟩ ⟨t, ht'⟩ hb ht hsmall hnorm

#print axioms single_foreign_denominator
#print axioms dyadic_endpoint_norm

end GolayDenominator
