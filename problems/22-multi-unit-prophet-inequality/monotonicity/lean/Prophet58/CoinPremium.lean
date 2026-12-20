import Prophet58.CoinCorrection
import Prophet58.CoinProduct

/-! A supporting line for the premium of a Poisson-binomial count
at an integer mean. -/
namespace Prophet58.Coin
noncomputable section
open Polynomial Real Bulk

theorem corrected_square (n k : ℕ) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (e : ((n+1:ℕ):ℝ)*a = k) :
    (expect (above k) (ber a ^ (n+1)))^2 ≤
      Coin.coeff^2*(((n+1:ℕ):ℝ)*a*(1-a)-saving) := by
  push_cast at e ⊢
  have hk : 0 < (k:ℝ) := by rw [← e]; positivity
  have hu : (k:ℝ) < n+1 := by rw [← e];exact mul_lt_of_lt_one_right (by positivity) hb
  let m := n+1-k
  have hn : k < n+1 := by exact_mod_cast hu
  have r : n+1=k+m := by unfold m;omega
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have b : 0 < 1-a := sub_pos.mpr hb
  have eq : (n:ℝ)+1=k+m := by exact_mod_cast r
  have x : a=(k:ℝ)/(k+m:ℝ) := by
    rw [eq_div_iff (by positivity),← eq,mul_comm];exact e
  have y : 1-a=(m:ℝ)/(k+m:ℝ) := by rw [x]; field_simp
  let v : ℝ := k*(1-a)
  have hv : 0 < v := mul_pos hk b
  let h := (√v)⁻¹
  have z : h^2=1/v := by rw [show h=(√v)⁻¹ by rfl,inv_pow,sq_sqrt hv.le,one_div]
  have t : (k:ℝ)*m*h^2=k+m := by
    rw [z]
    unfold v
    rw [y]
    field_simp
  have u := refined hk hm (show 0 < h from inv_pos.mpr (sqrt_pos.mpr hv)) x y t
  rw [at_mean n k a e,r,coefficient k m ha,e]
  change (v * peak k m a (1-a))^2 ≤ Coin.coeff^2*(v-saving)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left u (sq_nonneg v)).trans
  rw [mul_pow Coin.coeff,z]
  exact le_of_eq (by field_simp;ring)

theorem binomial_line (n k : ℕ) (a u : ℝ) (ha : 0 ≤ a) (hb : a < 1)
    (e : (n:ℝ)*a=k) (hu : Coin.coeff^2*saving ≤ u^2) :
    2*u*expect (above k) (ber a ^ n) ≤
      u^2 + Coin.coeff^2*((n:ℝ)*a*(1-a)-saving) := by
  rcases n with _|n
  · simp only [pow_zero,on_one,above_dirac,Nat.cast_zero]
    linarith only [hu]
  rcases ha.eq_or_lt with rfl | ha
  · rw [show ber 0 = 1 by simp [ber],one_pow,on_one,above_dirac]
    linarith only [hu]
  linarith only [corrected_square n k a ha hb e,
    sq_nonneg (u-expect (above k) (ber a ^ (n+1)))]

def score (u : ℝ) (b i : ℕ) : ℝ :=
  (2*u)*above b i+(-(Coin.coeff^2))*((i:ℝ)-b)^2

theorem score_formula (P : ℝ[X]) (u : ℝ) (b : ℕ) :
    expect (score u b) P = 2*u*expect (above b) P-Coin.coeff^2*centered P b := by
  unfold score
  simpa only [centered,sub_eq_add_neg,neg_mul] using
    linear P (above b) (fun i => ((i:ℝ)-b)^2) (2*u) (-(Coin.coeff^2))

theorem bernoulli_line {ι : Type} {s : Finset ι} {p : ι → ℝ} {u : ℝ} {b : ℕ}
    (hu : Coin.coeff^2*saving ≤ u^2) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hb : drift (coins s p) = b) :
    2*u*expect (above b) (coins s p) ≤
      u^2+Coin.coeff^2*(centered (coins s p) b-saving) := by
  obtain ⟨j,k,n,a,e,ha,hz,d,le⟩ := reduction (score u b) b hp hb
  rw [score_formula,score_formula] at le
  have A : expect (above b) (X^j * ber a ^ n) = expect (above k) (ber a ^ n) := by
    rw [e,shift_above]
  have B : centered (X^j * ber a ^ n) b = (n:ℝ)*a*(1-a) := by
    rw [e,Nat.cast_add,shift_center,← d]
    exact (bin_moments a n).2.2
  rw [A,B] at le
  linarith only [le,binomial_line n k a u ha hz d hu]

end
end Prophet58.Coin
