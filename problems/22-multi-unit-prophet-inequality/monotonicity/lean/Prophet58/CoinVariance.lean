import Prophet58.CoinLaw

/-! Integration of the squared jump bounds the accumulated variances. -/
namespace Prophet58.Coin.Grid
noncomputable section
open Polynomial Bulk

variable {m : ℕ} (G : Grid m) {i j : ℕ}

def budget (i : ℕ) :=
  ((m:ℝ)+2)*integral m (G.x i) + G.δ*G.x i

theorem transit (h : j ≤ i) (hi : i < G.N) :
    (G.x (i+1)-G.x j)*(G.gap i ^ 2+G.δ) ≤
      G.budget (i+1)-G.budget j := by
  have ub := G.x_bound hi
  have w := G.inc (Nat.le_succ_of_le h)
  have t := integral_step (G.x_pos j) w le_rfl ub
  rw [div_mul_eq_mul_div,(div_le_iff₀ (by positivity : 0 < (m:ℝ)+2))] at t
  have ge : G.gap i ≤ 1+feedback m (G.x (i+1))-G.x (i+1) :=
    sub_le_sub (add_le_add le_rfl (G.lower _ hi)) le_rfl
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.gap_nonneg hi) ge 2)
    (sub_nonneg.mpr w)
  unfold budget
  linarith only [t,u]

theorem cost_step (e : i < G.N) :
    (1-G.chance i)*G.budget i + G.chance i*G.budget (G.L (i+1)) +
       G.δ*G.gap i ≤ G.budget (i+1) := by
  have a := mul_le_mul_of_nonneg_left (G.transit le_rfl e)
    (sub_nonneg.mpr (G.prob e).2)
  have b := mul_le_mul_of_nonneg_left (G.transit (G.lag i) e) (G.prob e).1
  have u : (1-G.chance i)*(G.x (i+1)-G.x i) +
        G.chance i*(G.x (i+1)-G.x (G.L (i+1))) = G.chance i := by
    linarith only [G.next_mean e]
  have g : G.gap i ≤ 1 := by
    unfold gap
    linarith only [G.inc ((G.lag i).trans (Nat.le_succ i))]
  have r : G.δ*G.gap i ≤ G.chance i*(G.gap i^2+G.δ) := by
    have d := G.normalize e
    rw [width_eq] at d
    have c := mul_le_mul_of_nonneg_left g (mul_nonneg (G.prob e).1 G.hp.le)
    linarith only [congrArg (fun z => z*G.gap i) d,c]
  have y := congrArg (fun t : ℝ => t*(G.gap i ^ 2+G.δ)) u
  dsimp only at y
  linarith only [a,b,y,r]

theorem variance_bound (h : i ≤ G.N) : G.variance i ≤ G.budget i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [variance,pgf,x_zero,centered,on_one,budget,integral_zero]
    | succ i =>
      have ea : i < G.N := h
      have t := ih i (by omega) ea.le
      have u := ih _ (Nat.lt_succ_of_le (G.lag i)) ((G.lag i).trans ea.le)
      rw [variance_step _ ea]
      exact (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left t (sub_nonneg.mpr (G.prob ea).2))
          (mul_le_mul_of_nonneg_left u (G.prob ea).1)) le_rfl).trans (G.cost_step ea)

theorem terminal_variance :
    centered (G.pgf G.N) (m+2:ℝ) ≤
      ((m:ℝ)+2)*area m 1 + G.δ*((m:ℝ)+2) := by
  have t := G.variance_bound (le_refl G.N)
  rw [variance,budget,x_top,integral_full] at t
  exact t

end
end Prophet58.Coin.Grid
