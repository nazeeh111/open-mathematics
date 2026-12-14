import Prophet58.PairJump
import Prophet58.Calibrated

/-! A quadratic variable for each live slot count, shifted to
charge part of the payment to the length of the forced suffix. -/
namespace Prophet58.Pair
noncomputable section

def square (s : ℝ) := (s+47/100)^2

theorem square_nn (s : ℝ) : 0 ≤ square s := sq_nonneg _

theorem terminal {j y : ℝ} (h : 1 ≤ j) :
    14/5*(y-23/100*j) ≤ square y := by
  unfold square
  linarith only [h,sq_nonneg (y-93/100)]

theorem last_step {p x g l r c : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (h : l ≤ r)
    (e : 0 < x+47/100 → p*(g^2-r) ≤ r-l+c) :
    mix p 0 (square x+l) ≤ square (x-p*g)+r+c := by
  unfold square mix
  have q := sub_nonneg.mpr hu
  by_cases ht : 0 < x+47/100
  · have a := mul_le_mul_of_nonneg_left (e ht) q
    linarith only [a,mul_nonneg hp (sq_nonneg (x+47/100-g)),mul_nonneg hp hc,
      mul_nonneg (sq_nonneg p) hr]
  · have a := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hg) (le_of_not_gt ht)
    linarith only [a,mul_nonneg hp (sq_nonneg (x+47/100)),sq_nonneg (p*g),
      mul_nonneg q (sub_nonneg.mpr h),mul_nonneg hp hr,hc]

theorem first_step {p x g a l r c : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hc : 0 ≤ c) (hr : a ≤ r)
    (e : p*(g^2-(r-a)) ≤ r-l+c) :
    mix p (square (x-g)+a) (square x+l) ≤ square (x-p*g)+r+c := by
  have q := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hu)
  unfold square mix
  linarith only [q,mul_nonneg hp hc,mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hr)]

def bound (F : ℝ → ℝ) (N : ℝ) (b : ℕ) (y : ℝ) :=
  square (y-b)+F (instant N b)

def net (N y : ℝ) (t : Tree) :=
  14/5 * (cost y t-23/100*forced t) - sumFee (fee N) t

theorem net_step (N y p w z : ℝ) (s r : Tree) :
    net N y (.step p w z s r) = mix p (net N w s) (net N z r)-fee N p := by
  simp only [net,cost,forced,sumFee,mix]
  ring

theorem forced_nn {cap M y : ℝ} {b : ℕ} {f : ℝ → ℝ} {t : Tree}
    (h : Valid M cap f b y t) : 0 ≤ forced t := by
  induction h with
  | full => exact le_rfl
  | forced _ _ a c => exact a.trans c
  | step _ _ hp _ hu _ _ _ _ i j =>
    exact add_nonneg (mul_nonneg hp.le i) (mul_nonneg (sub_nonneg.mpr hu.le) j)

theorem net_zero {N M y cap : ℝ} {b : ℕ} {f : ℝ → ℝ} {t : Tree}
    (hn : 0 < N) (h : Valid M cap f b y t) (hz : y=0) : net N y t ≤ 0 := by
  rw [net,zero_cost h hz]
  linarith only [forced_nn h,sum_nonneg h (fun p _ _ => fee_nn hn p)]

theorem net_empty {N y : ℝ} {b : ℕ} {t : Tree} (h : Fits 0 b t) : net N y t = 0 := by
  cases h
  simp [net,cost,forced,sumFee]

theorem time_mono {N : ℝ} (hn : 0 < N) (b : ℕ) :
    0 ≤ instant N b ∧ instant N b ≤ instant N (b+1) := by
  unfold instant
  rw [Nat.cast_succ]
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) hn.le⟩

end
end Prophet58.Pair
