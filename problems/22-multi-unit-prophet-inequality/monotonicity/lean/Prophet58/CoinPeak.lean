import Prophet58.CoinBinomial
import Prophet58.BulkPeak

/-! A bound uniform in both parameters of the binomial law. -/
namespace Prophet58.Coin
noncomputable section
open Real Polynomial Bulk

theorem peak_all {k m : ℕ} {a b h : ℝ}
    (hk : 0 < (k:ℝ)) (hm : 0 < (m:ℝ)) (hh : 0 < h)
    (ha : a=(k:ℝ)/(k+m:ℝ)) (hb : b=(m:ℝ)/(k+m:ℝ))
    (eh : (k:ℝ)*m*h^2=k+m) :
    peak k m a b ≤ 399/1000*h := by
  by_cases hu : 4 ≤ m
  · exact peak_bound k m hk hu hh ha hb eh
  have bound := (residual_lower le_rfl).trans_le
    (residual_anti (Nat.cast_pos.mp hm) (by omega : m ≤ 4))
  have ap : 0 < a := by rw [ha]; positivity
  have bp : 0 < b := by rw [hb]; positivity
  have cn : 0 < ((k+m).choose m:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m k))
  have hp : 0 < peak k m a b := by unfold peak; positivity
  rw [← log_le_log_iff hp (by positivity),log_peak k m hk hm hh ha hb eh,
    log_mul (by norm_num) hh.ne']
  have v := residual_anti (Nat.cast_pos.mp hk) (Nat.le_add_right k m)
  linarith only [v,bound]

theorem premium_square (n k : ℕ) (a : ℝ) (ha : 0 ≤ a) (hb : a < 1)
    (e : (n:ℝ)*a = k) :
    (expect (above k) (ber a ^ n))^2 ≤ (399/1000:ℝ)^2*((n:ℝ)*a*(1-a)) := by
  rcases n with _|n
  · have u : k=0 := by simpa using e.symm
    simp [u,on_one,above_dirac]
  rcases ha.eq_or_lt with rfl | ha
  · have u : k=0 := by simpa using e.symm
    have b : ber 0 = 1 := by simp [ber]
    simp [b,u,on_one,above_dirac]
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
  have u := peak_all hk hm (show 0 < h from inv_pos.mpr (sqrt_pos.mpr hv)) x y t
  have w : 0 ≤ peak k m a (1-a) := by unfold peak;positivity
  rw [at_mean n k a e,r,coefficient k m ha]
  rw [e]
  change (v * peak k m a (1-a))^2 ≤ (399/1000:ℝ)^2*v
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w u 2) (sq_nonneg v)).trans
  rw [mul_pow (399/1000:ℝ) h,z]
  exact le_of_eq (by field_simp; ring)

end
end Prophet58.Coin
