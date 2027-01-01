import Direct.RepeatCoinPath

/-!
# Integrating the coin bounds over a residual error set

Mass is measured against the full Boolean cube, including when a
particular face is specified. At an early occurrence, the retained face
has at least the reciprocal of two to the cutoff as its mass. This
converts a bound on the input average into one on the sum of weights.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut Prune

section Sums

variable {α : Type} (L : List α) (f g : α → ℝ)

theorem total_add : total L (fun a => f a + g a) = total L f + total L g := by
  simp only [total_fin,sum_add_distrib]

theorem total_scale (c : ℝ) : total L (fun a => c * f a) = c * total L f := by
  simp only [total_fin,mul_sum]

theorem total_one : total L (fun _ => 1) = L.length := by
  simp [total_fin]

theorem total_nonneg (h : ∀ a, 0 ≤ f a) : 0 ≤ total L f := by
  rw [total_fin]
  exact sum_nonneg fun _ _ => h _

theorem total_cauchy :
    total L (fun a => f a * g a) ^ 2 ≤
    total L (fun a => f a ^ 2) * total L (fun a => g a ^ 2) := by
  simp only [total_fin]
  exact sum_mul_sq_le_sq_mul_sq _ (fun i => f (L.get i)) (fun i => g (L.get i))

end Sums

variable {I : Type} [DecidableEq I] [Fintype I]

/-- The residual errors of the preceding hypothesis. -/
def errors (f h : Input I → Bool) : Finset (Input I) :=
  univ.filter fun x => f x ≠ h x

/-- Joint mass of membership in R and agreement with all retained pins. -/
def mass (R : Finset (Input I)) (F : Face I) : ℝ :=
  (∑ x ∈ R, if Fits F x then (1 : ℝ) else 0) / Fintype.card (Input I)

theorem mass_nonneg (R : Finset (Input I)) (F : Face I) : 0 ≤ mass R F := by
  unfold mass
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

theorem mass_blank (R : Finset (Input I)) :
    mass R blank = (R.card : ℝ) / Fintype.card (Input I) := by
  simp [mass,Fits,blank]

theorem mass_univ_blank : mass (univ : Finset (Input I)) blank = 1 := by
  rw [mass_blank,card_univ,div_self]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem face_mass (F : Face I) : 2^width F * mass univ F = 1 := by
  have h := avg_write F (fun _ => 1)
  have one : avg (fun _ : Input I => 1) = 1 := by
    simp only [avg,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self (volume_pos I).ne'
  rw [one] at h
  have e := congrArg (fun q : ℚ => (q : ℝ)) h.symm
  simpa only [mass,restrictedAvg,avg,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,apply_ite Rat.cast,
    Rat.cast_zero,Rat.cast_one] using e

/-- Interchange the sum over occurrences and the sum over inputs. -/
theorem total_mass_le (U : List (Entry I)) (R : Finset (Input I))
    (w : ℕ → ℝ) (b : ℝ) (h : ∀ x, total U (onInput x w) ≤ b) :
    total U (fun e => w e.prior * mass R e.face) ≤ b * mass R blank := by
  calc
    _ = (∑ x ∈ R, total U (onInput x w)) / Fintype.card (Input I) := by
      simp only [total_fin]
      rw [sum_comm,div_eq_mul_inv,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [mass,onInput,div_eq_mul_inv,← mul_assoc,Finset.mul_sum,
        mul_ite,mul_one,mul_zero]
    _ ≤ (∑ _x ∈ R, b) / Fintype.card (Input I) :=
      div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mass_blank,← mul_div_assoc,mul_comm]

variable {D : ℕ} {t : DT I} {p : Plan I} {U : List (Entry I)}

/-- A sublist can select any class of the original billed occurrences. -/
theorem sublist_mass (sub : U.Sublist (billed D t p)) (R : Finset (Input I)) :
    total U (fun e => weight e.prior * mass R e.face) ≤ D * mass R blank := by
  apply total_mass_le
  intro x
  refine (total_sublist _ sub ?_).trans (input_weight D t p x)
  intro e
  unfold onInput
  split
  · exact weight_nonneg _
  exact le_rfl

theorem sublist_square_mass (sub : U.Sublist (billed D t p)) (R : Finset (Input I)) :
    total U (fun e => weight e.prior ^ 2 * mass R e.face) ≤ 2 * mass R blank := by
  simp only [weight_sq]
  apply total_mass_le
  intro x
  refine (total_sublist _ sub ?_).trans (input_quarter D t p x)
  intro e
  unfold onInput
  split
  · positivity
  exact le_rfl

omit [Fintype I] in
/-- Late occurrences can be charged against the original leaf count. -/
theorem sublist_weight (sub : U.Sublist (billed D t p)) :
    total U (fun e => weight e.prior) ≤ t.leaves := by
  calc
    _ ≤ total U (fun _ => 1) := total_mono _ _ (fun _ _ => weight_le_one _)
    _ = U.length := total_one _
    _ ≤ (t.leaves : ℝ) := Nat.cast_le.mpr
      (sub.length_le.trans (entries_size D t p [] blank 0).le)

/-- The bound uses the width of each retained face, even when some
original questions are repeated. -/
theorem early_weight {a : ℕ} (sub : U.Sublist (billed D t p))
    (early : ∀ e ∈ U, width e.face < a) :
    total U (fun e => weight e.prior) ≤ (D : ℝ) * 2^a := by
  calc
    _ ≤ total U (fun e => 2^a * (weight e.prior * mass univ e.face)) := by
      apply total_mono
      intro e he
      have h : (1 : ℝ) ≤ 2^a * mass univ e.face := by
        rw [← face_mass e.face]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (early _ he).le) (mass_nonneg _ _)
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (weight_nonneg _) h
    _ ≤ _ := by
      rw [total_scale]
      have h := sublist_mass sub univ
      rw [mass_univ_blank,mul_one] at h
      rw [mul_comm (D : ℝ)]
      exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Joint masses over any set of residual errors. Even after multiplying
each squared survival weight by one plus the number of prior skips,
their total is at most four times the global error. -/
theorem weighted_mass (sub : U.Sublist (billed D t p)) (R : Finset (Input I)) :
    total U (fun e => weight e.prior ^ 2 * (1 + e.prior) * mass R e.face) ≤
      4 * mass R blank := by
  apply total_mass_le U R (fun j => weight j ^ 2 * (1+j))
  intro x
  refine (total_sublist _ sub ?_).trans (input_square_linear D t p x)
  intro e
  unfold onInput
  split
  · positivity
  exact le_rfl

/-- In particular this applies to every data-dependent skip policy
on the comparison tree, with the actual disagreement set. -/
theorem weighted_error (D : ℕ) (t : DT I) (p : Plan I) (f h : Input I → Bool) :
    total (billed D t p) (fun e =>
      (1/4 : ℝ)^e.prior * (1 + e.prior) * mass (errors f h) e.face) ≤
        4 * ((errors f h).card : ℝ) / Fintype.card (Input I) := by
  have hsub : (billed D t p).Sublist (billed D t p) := List.Sublist.refl _
  simpa only [weight_sq,mass_blank,mul_div_assoc] using weighted_mass hsub (errors f h)

end Direct.Repetition.CoinPath
