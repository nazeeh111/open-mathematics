import Monotone.Transcript

/-! The weighted query comparison. All probabilities are finite rational
sums. The losses allow a set of positions pinned to one before replay. -/
namespace CubeTree.GuardWeight

open Finset
variable {I X F : Type} [Fintype I] [Fintype X] [Fintype F]
  [DecidableEq I] [DecidableEq X]

/- A lost row can have a position above threshold only if a different
marked row also uses it. No independence from the loss event is needed. -/
omit [Fintype I] [Fintype X] [Fintype F] in
theorem another (rows : I → Finset X) (w : I → ℚ) (a : I) (x : X)
    (J : Finset I) (limit : ℚ) (ha : w a ≤ limit) (nn : 0 ≤ limit)
    (large : limit < ∑ i ∈ J, if x ∈ rows i then w i else 0) :
    ∃ i ∈ J, i ≠ a ∧ x ∈ rows i := by
  by_contra! h
  have eq : (∑ i ∈ J, if x ∈ rows i then w i else 0) =
      if a ∈ J then if x ∈ rows a then w a else 0 else 0 := by
    by_cases hx : a ∈ J
    · rw [if_pos hx]
      exact sum_eq_single_of_mem a hx fun i hi hi' => if_neg (h i hi hi')
    rw [if_neg hx]
    exact sum_eq_zero fun i hi => if_neg (h i hi (fun he => hx (he ▸ hi)))
  rw [eq] at large
  split at large
  · split at large <;> linarith
  linarith

/- Count a nonnegative cost once per incident row. -/
omit [Fintype I] [DecidableEq I] in
theorem incidence (H : F → Finset X) (u : X → ℚ) (D : ℚ) (nn : ∀ x, 0 ≤ u x)
    (cap : ∀ x, (∑ f, if x ∈ H f then (1:ℚ) else 0) ≤ D) :
    (∑ f, ∑ x ∈ H f, u x) ≤ D * ∑ x, u x := by
  calc
    _ = ∑ x, (∑ f, if x ∈ H f then (1:ℚ) else 0) * u x := by
      simp only [sum_mul, ite_mul, one_mul, zero_mul]
      rw [sum_comm (s := univ) (t := univ) (f := fun x f => if x ∈ H f then u x else 0)]
      exact sum_congr rfl fun f _ => by simp [← sum_filter]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cap x) (nn x)

/- Apply the incidence bound to the mass of individual selected rows. -/
omit [DecidableEq I] in
theorem sharing (H : F → Finset X) (P : I → Finset X) (u : X → ℚ) (D : ℚ)
    (nn : ∀ x, 0 ≤ u x)
    (cap : ∀ x, (∑ f, if x ∈ H f then (1:ℚ) else 0) ≤ D) :
    (∑ f, ∑ x ∈ H f, ∑ i, if x ∈ P i then u x else 0) ≤
      D * ∑ i, ∑ x ∈ P i, u x := by
  have bound := incidence H (fun x => ∑ i, if x ∈ P i then u x else 0) D
    (fun x => sum_nonneg fun i _ => by split <;> first | exact nn x | exact le_rfl) cap
  rw [sum_comm (s := univ) (t := univ) (f := fun x i => if x ∈ P i then u x else 0)] at bound
  have eq (i : I) : (∑ x, if x ∈ P i then u x else 0) = ∑ x ∈ P i, u x := by
    simp [← sum_filter]
  simpa only [eq] using bound

/- Witnesses are rows charged when their last eligible slot is read.
The tested cost u is zero outside the actual path. -/
omit [Fintype I] [DecidableEq I] in
theorem charges (H : F → Finset X) (u : X → ℚ) (bill : F → ℚ) (D : ℚ)
    (nn : ∀ x, 0 ≤ u x)
    (cap : ∀ x, (∑ f, if x ∈ H f then (1:ℚ) else 0) ≤ D)
    (paid : ∀ f, bill f ≤ 2 * ∑ x ∈ H f, u x) :
    (∑ f, bill f) ≤ 2*D * ∑ x, u x := by
  calc
    _ ≤ ∑ f, 2 * ∑ x ∈ H f, u x := sum_le_sum fun f _ => paid f
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (incidence H u D nn cap) (by norm_num)

/- Combining the two losses with the charge at each zero. The equation
4 D² p = 1 specifies the marking density without dividing by D. -/
theorem weighted {D p S V L A : ℚ} (pp : 0 < p)
    (scale : 4*D^2*p = 1)
    (loss : L ≤ 2*p*D^2*V + 2*p^2*D^2*S)
    (survive : p*S ≤ L + 2*D*A) :
    S ≤ 16*D^3*A + 4*D^2*V := by
  apply le_of_mul_le_mul_left _ pp
  have h := congrArg (fun t : ℚ => t*(p*S-4*D*A)) scale
  dsimp at h
  linarith

end CubeTree.GuardWeight
