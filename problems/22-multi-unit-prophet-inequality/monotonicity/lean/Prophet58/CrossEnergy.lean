import Prophet58.CrossVisits
import Prophet58.CrossCall

/-! In the comparison to a shorter horizon the coefficient of the
linear term is negative. The variance of the gain is controlled by
one square plus twice the reward scale times a Bellman slack. -/
namespace Prophet58.Crossing
noncomputable section
open Threshold Score Set MeasureTheory
set_option maxHeartbeats 2500000

variable {n k i j : ℕ} {h p : ℝ} {f : ℝ → ℝ} {R : Sum}

theorem Visits.line_le (hR : Visits n k R) (D : Table)
    (hn : ∀ i j, 0 ≤ D i j) :
    R (Threshold.line D) ≤ D n k := by
  induction hR with
  | empty j => exact hn 0 j
  | spent i => exact hn i 0
  | @visit n j S T P _ _ hs ht =>
    have c : Continuous (fun p => mix p (D n j) (D n (j+1))) := by
      unfold mix
      fun_prop
    have e : P.avg (Threshold.line D n j) = D (n+1) (j+1) -
        mix P.rate (D n j) (D n (j+1)) := by
      rw [← avg_mix]
      unfold Label.avg
      simp only [Threshold.line]
      rw [integral_sub (integrable_const _) (P.finite c),integral_const,
        measureReal_univ_eq_one,one_smul]
    rw [branch,e]
    linarith only [mix_mono (rate_range P).1 (rate_range P).2 hs ht]

theorem regular_line (D : Table) : Regular (Threshold.line D) := by
  intro i j
  unfold Threshold.line mix
  fun_prop

def slack (f : ℝ → ℝ) (h : ℝ) : Test :=
  fun i j p => gain f i (j+1) + (p/(1+h))*price f i j - f (p/(1+h))

def unpaid (f : ℝ → ℝ) (h : ℝ) : Test :=
  fun i j p => (1-i*h) * slack f h i j p

def energy (f : ℝ → ℝ) (h : ℝ) : Test :=
  fun i j p => (1-i*h) * (p*(1-p)*diff f i j^2)

def potential (f : ℝ → ℝ) (h : ℝ) : Table :=
  fun i j => f 1^2 - (1-i*h)*(f 1 - gain f i j)^2

theorem regular_unpaid (hf : Continuous f) (h : ℝ) : Regular (unpaid f h) := by
  intro i j
  unfold unpaid slack
  fun_prop

theorem regular_energy (f : ℝ → ℝ) (h : ℝ) : Regular (energy f h) := by
  intro i j
  unfold energy
  fun_prop

theorem small_rate (hh : 0 ≤ h) (hp : p ∈ unit) : p/(1+h) ∈ unit ∧ p/(1+h) ≤ p := by
  have b := div_le_self hp.1 (show (1:ℝ) ≤ 1+h by linarith)
  exact ⟨⟨div_nonneg hp.1 (by linarith),b.trans hp.2⟩,b⟩

theorem slack_nonneg (hf : Good f) (hh : 0 ≤ h) (hp : p ∈ unit) (i j : ℕ) :
    0 ≤ slack f h i j p := by
  have a := call_ge hf.cont (small_rate hh hp).1 (price f i j)
  rw [slack,gain_eq hf.cont]
  linarith only [a]

theorem drift (hf : Good f) (hh : 0 ≤ h) (hp : p ∈ unit) (i j : ℕ) :
    mix p (gain f i j) (gain f i (j+1)) - gain f (i+1) (j+1) ≤
      slack f h i j p := by
  obtain ⟨hg,hp'⟩ := small_rate hh hp
  have a := call_ge hf.cont hg (price f (i+1) j)
  rw [← gain_eq hf.cont,change] at a
  have b := mul_le_mul_of_nonneg_right hp' (diff_nonneg hf i j)
  unfold diff at a b
  unfold mix slack
  linarith only [a,b]

theorem square (p x y H A e : ℝ) (hH : H ∈ Icc 0 A)
    (he : 0 ≤ e) (hd : mix p x y - H ≤ e) :
    p*(1-p)*(y-x)^2 - 2*A*e ≤
      mix p ((A-x)^2) ((A-y)^2) - (A-H)^2 := by
  have t := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hH.2)
  have w := sq_nonneg (mix p x y - H)
  unfold mix at t w ⊢
  linarith only [t,w,mul_nonneg hH.1 he]

theorem potential_nn (hf : Good f) (hh : 0 ≤ h) (i j : ℕ) :
    0 ≤ potential f h i j := by
  obtain ⟨l,r⟩ := hf.bounds i j
  unfold potential
  linarith only [mul_nonneg l (sub_nonneg.mpr r),mul_nonneg hf.pos.le l,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hh)
      (sq_nonneg (f 1 - gain f i j))]

theorem energy_point (hf : Good f) (hh : 0 ≤ h) (hp : p ∈ unit)
    (ht : i*h ≤ 1) (j : ℕ) :
    energy f h i j p - 2*f 1 * unpaid f h i j p ≤
    line (potential f h) i j p := by
  have g := square p _ _ _ _ _ (hf.bounds (i+1) (j+1))
    (slack_nonneg hf hh hp i j) (drift hf hh hp i j)
  have t := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr ht)
  have b := mul_nonneg hh (sq_nonneg (f 1 - gain f (i+1) (j+1)))
  unfold mix at t
  simp only [line,potential,energy,unpaid,diff,Nat.cast_succ,mix]
  linarith only [t,b]

theorem energy_le (hf : Good f) (v : Visits n k R) (hh : 0 ≤ h) (hn : n*h = 1) :
    R (energy f h) ≤ f 1^2 + 2*f 1*R (unpaid f h) := by
  have a := regular_energy f h
  have b : Regular (fun i j p => 2*f 1 * unpaid f h i j p) :=
    fun i j => continuous_const.mul (regular_unpaid hf.cont h i j)
  have c : Regular (fun i j p => energy f h i j p - 2*f 1 * unpaid f h i j p) :=
    fun i j => (a i j).sub (b i j)
  have d := v.mono c (regular_line (potential f h)) (by
    intro i hi j _ p hp
    exact energy_point hf hh hp
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hh).trans_eq hn) j)
  have e := d.trans (v.line_le _ (potential_nn hf hh))
  rw [v.sub a b,v.scale,potential,hn] at e
  linarith only [e]

end
end Prophet58.Crossing
