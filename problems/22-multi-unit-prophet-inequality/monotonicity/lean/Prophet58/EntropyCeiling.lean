import Prophet58.Harmonic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The scaled harmonic entropy and the fourth-order polynomial
ceiling. Successive differences compare both endpoints directly,
so no value of Euler's constant needs to be introduced.
-/
namespace Prophet58.Beta
noncomputable section
open Real Set

def corr (x : ℝ) := x/2 - x^2/12 + x^4/120
def slopeR (x : ℝ) := 1/2 - x/6 + x^3/30
def diffR (x : ℝ) := log (1+x) - x/(1+x) - corr x + corr (x/(1+x))

theorem corr_deriv (x : ℝ) : HasDerivAt corr (slopeR x) x := by
  unfold corr slopeR
  convert (((hasDerivAt_id' x).div_const 2).sub ((hasDerivAt_pow 2 x).div_const 12)).add
    ((hasDerivAt_pow 4 x).div_const 120) using 1
  norm_num
  ring

theorem diff_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt diffR (-(x^6*(5+5*x+x^2))/(30*(1+x)^5)) x := by
  have h := (hasDerivAt_id' x).const_add 1
  have a := (hasDerivAt_id' x).div h (by linarith)
  unfold diffR
  convert (((h.log (by linarith)).sub a).sub (corr_deriv x)).add
    ((corr_deriv (x/(1+x))).comp x a) using 1
  unfold slopeR
  have v : 0 < 1+x := by linarith
  field_simp
  ring

theorem diff_nonpos {x : ℝ} (hx : 0 ≤ x) : diffR x ≤ 0 := by
  have c : ContinuousOn diffR (Ici 0) :=
    fun _ ht => (diff_deriv ht).continuousAt.continuousWithinAt
  have hm : AntitoneOn diffR (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) c
    · exact fun _ ht => (diff_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have he : 0 ≤ t := interior_subset ht
      rw [(diff_deriv he).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have z := hm (left_mem_Ici) hx hx
  simpa [diffR,corr] using z

theorem one_gap {n : ℕ} (hn : 0 < n) :
    centered n - centered (n+1) ≤ corr (1/(n:ℝ)) - corr (1/((n:ℝ)+1)) := by
  have h : 0 < (n:ℝ) := by positivity
  have t := diff_nonpos (show 0 ≤ 1/(n:ℝ) by positivity)
  rw [diffR,show 1+1/(n:ℝ) = ((n:ℝ)+1)/n by field_simp,
    show (1/(n:ℝ))/(((n:ℝ)+1)/n) = 1/((n:ℝ)+1) by field_simp,
    log_div (by positivity) h.ne'] at t
  rw [centered,centered,harmonic_next,Nat.cast_succ]
  linarith only [t]

theorem correction_gap {n j : ℕ} (hn : 0 < n) (hj : n ≤ j) :
    centered n - centered j ≤ corr (1/(n:ℝ)) - corr (1/(j:ℝ)) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.cast_succ]
    linarith only [ih,one_gap (hn.trans_le hj)]

theorem correction_simple {n j : ℕ} (hn : 0 < n) (hj : n ≤ j) :
    centered n - centered j ≤ (1/(n:ℝ) - 1/(j:ℝ))/2 := by
  let x := 1/(n:ℝ)
  let y := 1/(j:ℝ)
  have a : x ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ))).mpr
    (by exact_mod_cast hn)
  have b : y ≤ x := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj)
  have u : 0 ≤ y := by unfold y; positivity
  have c := pow_le_one₀ (u.trans b) a (n := 2)
  have d := pow_le_one₀ u (b.trans a) (n := 2)
  have e : 0 ≤ x^2-y^2 := sub_nonneg.mpr (pow_le_pow_left₀ u b 2)
  refine (correction_gap hn hj).trans ?_
  change corr x - corr y ≤ (x-y)/2
  unfold corr
  linarith only [mul_nonneg e (show 0 ≤ 10-(x^2+y^2) by linarith only [c,d])]

theorem half (k m : ℕ) : info k m ≤ 1/2 := by
  have s := correction_simple (n := k+1) (j := k+m+3) (by omega) (by omega)
  have t := correction_simple (n := m+2) (j := k+m+3) (by omega) (by omega)
  rw [entropy]
  push_cast at s t
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ k+1))
    (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ m+2)))
  exact le_of_eq (by field_simp; ring)

def ceiling (K M : ℝ) :=
  1/2 - (1/K + 1/M - 1/(K+M))/12 + (1/K^3 + 1/M^3)/120

theorem corr_sum {K M : ℝ} (hk : 0 < K) (hm : 0 < M) :
    K*(corr (1/K)-corr (1/(K+M))) + M*(corr (1/M)-corr (1/(K+M)))
      = ceiling K M - 1/(120*(K+M)^3) := by
  unfold corr ceiling
  field_simp
  ring

theorem fourth (k m : ℕ) : info k m ≤ ceiling (k+1) (m+2) := by
  have s := correction_gap (n := k+1) (j := k+m+3) (by omega) (by omega)
  have t := correction_gap (n := m+2) (j := k+m+3) (by omega) (by omega)
  rw [entropy]
  push_cast at s t
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ k+1))
    (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ m+2)))
  rw [show (k:ℝ)+m+3 = k+1+(m+2:ℝ) by ring,corr_sum (by positivity) (by positivity)]
  exact sub_le_self _ (by positivity)

end
end Prophet58.Beta
