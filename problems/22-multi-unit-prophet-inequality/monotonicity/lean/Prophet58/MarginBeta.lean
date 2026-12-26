import Prophet58.AffineTail

/-! Stochastic order for the beta averages that price the interior
decisions of a calibrated schedule. Exponents start at zero. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold

def density (k m : ℕ) (x : ℝ) := Beta.norm k m * Beta.dens k m x

def average (k m : ℕ) (F : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, density k m x * F x

variable {k m i j : ℕ} {F : ℝ → ℝ}

theorem density_cont (k m : ℕ) : Continuous (density k m) :=
  continuous_const.mul (dens_cont k m)

theorem density_nn (k m : ℕ) {x : ℝ} (hx : x ∈ unit) : 0 ≤ density k m x :=
  mul_nonneg (norm_pos _ _).le (weight_pos _ _ hx)

theorem average_nn (k m : ℕ) (hf : ∀ x ∈ unit, 0 ≤ F x) : 0 ≤ average k m F :=
  intervalIntegral.integral_nonneg zero_le_one
    (fun x hx => mul_nonneg (density_nn k m hx) (hf x hx))

private theorem center (hc : Continuous F) (k m : ℕ) (c : ℝ) :
    average k m (fun x => F x - c) = average k m F - c := by
  simp only [average,mul_sub]
  rw [intervalIntegral.integral_sub (((density_cont k m).mul hc).intervalIntegrable _ _)
      (((density_cont k m).mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const]
  have n : (∫ x in (0:ℝ)..1, density k m x) = 1 := by
    unfold density
    rw [intervalIntegral.integral_const_mul]
    exact Beta.normalized k m
  rw [n, one_mul]

theorem crossing {a : ℝ} (ha : a ∈ unit) (hc : Continuous F) (hm : MonotoneOn F unit)
    (below : ∀ x ∈ unit, x ≤ a → density i j x ≤ density k m x)
    (above : ∀ x ∈ unit, a ≤ x → density k m x ≤ density i j x) :
    average k m F ≤ average i j F := by
  rw [← sub_le_sub_iff_right (F a),← center hc,← center hc]
  have t : Continuous (fun x => F x - F a) := hc.sub continuous_const
  apply intervalIntegral.integral_mono_on zero_le_one
    (((density_cont k m).mul t).intervalIntegrable _ _)
    (((density_cont i j).mul t).intervalIntegrable _ _)
  intro x hx
  rcases le_total x a with l|u
  · exact mul_le_mul_of_nonpos_right (below x hx l) (sub_nonpos.mpr (hm hx ha l))
  · exact mul_le_mul_of_nonneg_right (above x hx u) (sub_nonneg.mpr (hm ha hx u))

theorem add_selection (k m : ℕ) (hc : Continuous F) (hm : MonotoneOn F unit) :
    average k m F ≤ average (k+1) m F := by
  let a := ((k:ℝ)+1)/(k+m+2:ℝ)
  have p : (0:ℝ) < k+m+2 := by positivity
  have q : (0:ℝ) < k+1 := by positivity
  have ha : a ∈ unit :=
    ⟨div_nonneg q.le p.le,(div_le_one p).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])⟩
  have key (x : ℝ) : density (k+1) m x*(k+1:ℝ) = density k m x*(x*(k+m+2:ℝ)) := by
    unfold density Beta.dens
    rw [pow_succ x k]
    linarith only [congrArg (fun v : ℝ => v*(x^k*x*(1-x)^m)) (Beta.left_coeff k m)]
  apply crossing ha hc hm
  · intro x hx h
    apply le_of_mul_le_mul_right _ q
    rw [key]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ p).mp h) (density_nn k m hx)
  · intro x hx h
    apply le_of_mul_le_mul_right _ q
    rw [key]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mp h) (density_nn k m hx)

theorem add_rejection (k m : ℕ) (hc : Continuous F) (hm : MonotoneOn F unit) :
    average k (m+1) F ≤ average k m F := by
  let a := ((k:ℝ)+1)/(k+m+2:ℝ)
  have p : (0:ℝ) < k+m+2 := by positivity
  have q : (0:ℝ) < m+1 := by positivity
  have ha : a ∈ unit :=
    ⟨by unfold a; positivity,(div_le_one p).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])⟩
  have key (x : ℝ) : density k (m+1) x*(m+1:ℝ) =
      density k m x*((1-x)*(k+m+2:ℝ)) := by
    unfold density Beta.dens
    rw [pow_succ (1-x) m]
    linarith only [congrArg (fun v : ℝ => v*(x^k*((1-x)^m*(1-x)))) (Beta.coefficient k m)]
  apply crossing ha hc hm
  · intro x hx h
    apply le_of_mul_le_mul_right _ q
    rw [key]
    exact mul_le_mul_of_nonneg_left (by linarith only [(le_div_iff₀ p).mp h])
      (density_nn k m hx)
  · intro x hx h
    apply le_of_mul_le_mul_right _ q
    rw [key]
    exact mul_le_mul_of_nonneg_left (by linarith only [(div_le_iff₀ p).mp h])
      (density_nn k m hx)

theorem order (hk : k ≤ i) (hl : j ≤ m) (hc : Continuous F) (hm : MonotoneOn F unit) :
    average k m F ≤ average i j F := by
  have u : average k m F ≤ average i m F :=
    (show Monotone fun a => average a m F from
      monotone_nat_of_le_succ fun a => add_selection a m hc hm) hk
  apply u.trans
  clear u
  induction m, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (add_rejection i n hc hm).trans ih

end
end Prophet58.Margin
