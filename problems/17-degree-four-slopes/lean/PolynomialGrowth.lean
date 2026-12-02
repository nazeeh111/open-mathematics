import Std

set_option autoImplicit false

namespace DegreeFourSlopes.PolynomialGrowth

/-- Encode the monomial X^i Y^j as the univariate monomial T^(i+d*j). -/
def exponent {d : Nat} (i j : Fin d) : Fin (d * d) :=
  ⟨i.val + d * j.val, by
    have h := Nat.add_lt_add_right i.isLt (d * j.val)
    have hj := Nat.mul_le_mul_left d (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ] at hj
    exact Nat.lt_of_lt_of_le h (by simpa [Nat.add_comm] using hj)⟩

def radixDigit {d : Nat} (e : Fin (d * d)) : Fin d × Fin d :=
  have hd : 0 < d := by
    by_cases hz : d = 0
    · subst d
      exact Fin.elim0 e
    · omega
  (⟨e.val % d, Nat.mod_lt _ hd⟩, ⟨e.val / d, (Nat.div_lt_iff_lt_mul hd).mpr e.isLt⟩)

theorem radixDigit_exponent {d : Nat} (i j : Fin d) :
    radixDigit (exponent i j) = (i, j) := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  apply Prod.ext
  · apply Fin.ext
    change (i.val + d * j.val) % d = i.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  · apply Fin.ext
    change (i.val + d * j.val) / d = j.val
    rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt i.isLt, Nat.zero_add]

theorem exponent_radixDigit {d : Nat} (e : Fin (d * d)) :
    exponent (radixDigit e).1 (radixDigit e).2 = e := by
  apply Fin.ext
  exact Nat.mod_add_div e.val d

theorem exponent_injective {d : Nat} (i j k l : Fin d)
    (h : exponent i j = exponent k l) : i = k ∧ j = l := by
  have h' := congrArg radixDigit h
  simpa only [radixDigit_exponent, Prod.mk.injEq] using h'

def flatten {A : Type} {d : Nat} (coeff : Fin d → Fin d → A) (e : Fin (d * d)) : A :=
  coeff (radixDigit e).1 (radixDigit e).2

theorem flatten_at_exponent {A : Type} {d : Nat}
    (coeff : Fin d → Fin d → A) (i j : Fin d) :
    flatten coeff (exponent i j) = coeff i j := by
  simp [flatten, radixDigit_exponent]

def wedge {A : Type} [Sub A] [Mul A] {d : Nat}
    (a b : Fin d → A) (i j : Fin d) : A :=
  a i * b j - a j * b i

/-- A nonzero wedge coefficient exists exactly when the encoded univariate
coefficient stream has a nonzero entry. This also applies over the rationals. -/
theorem encoded_wedge_nonzero_iff {A : Type} [Zero A] [Sub A] [Mul A] {d : Nat}
    (a b : Fin d → A) :
    (∃ i j, wedge a b i j ≠ 0) ↔ (∃ e, flatten (wedge a b) e ≠ 0) := by
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨exponent i j, by rwa [flatten_at_exponent]⟩
  · rintro ⟨e, h⟩
    exact ⟨(radixDigit e).1, (radixDigit e).2, h⟩

/-- Horner evaluation, with the constant coefficient first. -/
def evaluate (base : Int) : List Int → Int
  | [] => 0
  | c :: rest => c + base * evaluate base rest

private theorem zero_of_small_multiple {base c : Int}
    (hb : 0 < base) (hl : -base < c) (hu : c < base) (hm : c % base = 0) : c = 0 := by
  have he := Int.emod_add_ediv c base
  rw [hm, Int.zero_add] at he
  have hq : c / base = 0 := by
    by_cases h : c / base = 0
    · exact h
    by_cases hs : c / base < 0
    · have hh : c / base ≤ -1 := by omega
      have hh' := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hb)
      rw [Int.mul_neg, Int.mul_one] at hh'
      omega
    · have hh : 1 ≤ c / base := by omega
      have hh' := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hb)
      rw [Int.mul_one] at hh'
      omega
  rw [hq, Int.mul_zero] at he
  exact he.symm

/-- An integer polynomial with all coefficients strictly smaller in
absolute value than the positive evaluation base can vanish there only
when every coefficient vanishes. -/
theorem all_coefficients_zero_of_evaluation_zero (base : Int) (hb : 0 < base)
    (coeff : List Int) (hsmall : ∀ c ∈ coeff, -base < c ∧ c < base)
    (hz : evaluate base coeff = 0) :
    ∀ c ∈ coeff, c = 0 := by
  induction coeff with
  | nil => simp
  | cons a rest ih =>
    have hmod := congrArg (fun x : Int => x % base) hz
    change (a + base * evaluate base rest) % base = 0 % base at hmod
    rw [Int.add_mul_emod_self_left, Int.zero_emod] at hmod
    have ha := hsmall a (by simp)
    have ha0 := zero_of_small_multiple hb ha.1 ha.2 hmod
    change a + base * evaluate base rest = 0 at hz
    rw [ha0, Int.zero_add] at hz
    have hrest := (Int.mul_eq_zero.mp hz).resolve_left (Int.ne_of_gt hb)
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ha0
    · exact ih (fun x hx => hsmall x (List.mem_cons.mpr (Or.inr hx))) hrest c hmem

/-- After clearing denominators, a nonzero wedge entry survives evaluation
at any positive integer base greater than the absolute values of all
wedge coefficients. -/
theorem wedge_evaluation_ne_zero {d : Nat} (a b : Fin d → Int) (base : Int)
    (hb : 0 < base) (hsmall : ∀ i j, -base < wedge a b i j ∧ wedge a b i j < base)
    (hw : ∃ i j, wedge a b i j ≠ 0) :
    evaluate base (List.ofFn (flatten (wedge a b))) ≠ 0 := by
  intro hz
  have hbounds (c : Int) (hc : c ∈ List.ofFn (flatten (wedge a b))) :
      -base < c ∧ c < base := by
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hc
    exact hsmall (radixDigit e).1 (radixDigit e).2
  obtain ⟨e, he⟩ := (encoded_wedge_nonzero_iff a b).mp hw
  apply he
  exact all_coefficients_zero_of_evaluation_zero base hb _ hbounds hz _
    (List.mem_ofFn.mpr ⟨e, rfl⟩)

end DegreeFourSlopes.PolynomialGrowth

#print axioms DegreeFourSlopes.PolynomialGrowth.exponent_injective
#print axioms DegreeFourSlopes.PolynomialGrowth.encoded_wedge_nonzero_iff
#print axioms DegreeFourSlopes.PolynomialGrowth.wedge_evaluation_ne_zero
