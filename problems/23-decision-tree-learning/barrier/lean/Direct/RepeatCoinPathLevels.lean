import Direct.RepeatCoinPathCost

/-!
# Early and late batches

For separate batches use the count of leaves for late occurrences.
For early occurrences put one factor of the survival weight on each
side of Cauchy. This gives a bound in terms of the retained width.
-/

open UniformBarrier Real
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut Prune

variable {I : Type} [DecidableEq I] [Fintype I] {D a s : ℕ} {ρ : ℝ}
    {p : Plan I} {t : DT I} {U : List (Entry I)} {R : Finset (Input I)}

theorem late_root (sub : U.Sublist (billed D t p)) (size : t.leaves ≤ s)
    (err : mass R blank ≤ 2 * ρ) :
    charge U (fun e => √(mass R e.face)) ≤ 2 * √(s * ρ) := by
  have hρ : 0 ≤ ρ := by linarith only [err,mass_nonneg R blank]
  have count : (U.length : ℝ) ≤ s := Nat.cast_le.mpr
    (sub.length_le.trans ((entries_size D t p [] blank 0).le.trans size))
  have small : total U (fun e => weight e.prior ^ 2 * mass R e.face) ≤ 4 * ρ := by
    linarith only [sublist_square_mass sub R,err]
  have h := total_cauchy U (fun _ => 1)
    (fun e => weight e.prior * √(mass R e.face))
  simp only [one_mul,one_pow,total_one,mul_pow,Real.sq_sqrt (mass_nonneg _ _)] at h
  have sq : charge U (fun e => √(mass R e.face)) ^ 2 ≤ (2 * √(s * ρ)) ^ 2 := by
    refine (h.trans (mul_le_mul count small
      (total_nonneg _ _ (fun _ => mul_nonneg (sq_nonneg _) (mass_nonneg _ _)))
      (Nat.cast_nonneg _))).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  exact (Real.le_sqrt_of_sq_le sq).trans_eq (Real.sqrt_sq (by positivity))

theorem early_root_sq (sub : U.Sublist (billed D t p))
    (early : ∀ e ∈ U, width e.face < a) (err : mass R blank ≤ 2 * ρ) :
    charge U (fun e => √(mass R e.face)) ^ 2 ≤
      ((D : ℝ) * 2^a) * (D * (2 * ρ)) := by
  have small := (sublist_mass sub R).trans
    (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg D))
  have h := total_cauchy U (fun e => √(weight e.prior))
    (fun e => √(weight e.prior) * √(mass R e.face))
  have combine (e : Entry I) :
      √(weight e.prior) * (√(weight e.prior) * √(mass R e.face)) =
        weight e.prior * √(mass R e.face) := by
    rw [← mul_assoc,Real.mul_self_sqrt (weight_nonneg _)]
  simp only [combine,mul_pow,Real.sq_sqrt (weight_nonneg _),
    Real.sq_sqrt (mass_nonneg _ _)] at h
  exact h.trans (mul_le_mul (early_weight sub early) small
    (total_nonneg _ _ (fun _ => mul_nonneg (weight_nonneg _) (mass_nonneg _ _)))
    (by positivity))

theorem early_root (sub : U.Sublist (billed D t p))
    (early : ∀ e ∈ U, width e.face < a) (err : mass R blank ≤ 2 * ρ) :
    charge U (fun e => √(mass R e.face)) ≤ D * √(2^(a+1) * ρ) := by
  have hρ : 0 ≤ ρ := by linarith only [err,mass_nonneg R blank]
  have sq : charge U (fun e => √(mass R e.face)) ^ 2 ≤
      ((D : ℝ) * √(2^(a+1) * ρ)) ^ 2 := by
    refine (early_root_sq sub early err).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity),pow_succ (2 : ℝ)]
    ring
  exact (Real.le_sqrt_of_sq_le sq).trans_eq (Real.sqrt_sq (by positivity))

/-- Width zero gives no early occurrences, including at cutoff zero. -/
theorem early_root_budget (sub : U.Sublist (billed D t p))
    (early : ∀ e ∈ U, width e.face < a) (err : mass R blank ≤ 2 * ρ)
    (budget : 0 < a → D^3 * 2^a ≤ s) :
    charge U (fun e => √(mass R e.face)) ≤ √(2 * s * ρ / D) := by
  by_cases ha : 0 < a
  · have hρ : 0 ≤ ρ := by linarith only [err,mass_nonneg R blank]
    apply Real.le_sqrt_of_sq_le
    refine (early_root_sq sub early err).trans ?_
    by_cases hd : D = 0
    · simp [hd]
    have b : (D : ℝ)^3 * 2^a ≤ s := by exact_mod_cast budget ha
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))]
    linarith only [mul_le_mul_of_nonneg_right b hρ]
  cases U with
  | nil => exact Real.sqrt_nonneg _
  | cons e es => have := early e (by simp); omega

end Direct.Repetition.CoinPath
