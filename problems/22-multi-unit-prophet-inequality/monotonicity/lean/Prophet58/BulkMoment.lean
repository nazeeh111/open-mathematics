import Prophet58.BulkEdge
import Prophet58.EntropyCeiling
import Prophet58.Calibrated

/-! Uniform bounds on both stopped sums, without rounding any
probabilities or truncating either edge. -/
namespace Prophet58.Bulk
noncomputable section
open Real

variable {K M a h : ℝ}

theorem unit_eq (hk : 0 < K) (hm : 0 < M) (ha : a=K/(K+M))
    (hs : K*M*h^2=K+M) :
    1-a=M/(K+M) ∧
    (a*h)*((1-a)*h)=1/(K+M) ∧
    M*(a*h)*h=1 ∧ K*((1-a)*h)*h=1 := by
  have s : 1-a=M/(K+M) := by rw [ha];field_simp
  refine ⟨s,?_⟩
  rw [s,ha]
  refine ⟨?_,?_,?_⟩
  · field_simp
    left
    linear_combination hs
  · field_simp
    linear_combination hs
  · field_simp
    linear_combination hs

theorem size (hk : 0 < K) (hm : 0 < M) (hh : 0 < h) (hu : h ≤ 1/10000)
    (hs : K*M*h^2=K+M) : 10^8 ≤ M ∧ 1/K ≤ h^2 := by
  constructor
  · have j : 1 ≤ M*h^2 := by
      apply le_of_mul_le_mul_left _ hk
      linarith only [hs,hm]
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hu 2) hm.le
    linarith only [b,j]
  rw [div_le_iff₀ hk]
  apply le_of_mul_le_mul_left _ hm
  linarith only [hs,hk]

theorem moment (k m : ℕ) (hh : 0 < h) (hu : h ≤ 1/10000)
    (hs : (k+1:ℝ)*(m+2:ℝ)*h^2=(k+1:ℝ)+(m+2:ℝ)) :
    let r := Prophet58.rate k m
    stoppedMoment r (3*h) (forcePrice r (3001/1000*h)) (k+1) (m+2) ≤
      244188/1000000 := by
  let a := Prophet58.rate k m
  have hk : 0 < (k+1:ℝ) := by positivity
  have hm : 0 < (m+2:ℝ) := by positivity
  have ka : a=(k+1:ℝ)/((k+1:ℝ)+(m+2:ℝ)) := by
    rw [show (k+1:ℝ)+(m+2:ℝ)=k+m+3 by ring]
    rfl
  have pa : 0 < a := (rate_bounds k m).1
  have ua : a < 1 := (rate_bounds k m).2
  have pb := sub_pos.mpr ua
  have r := rates pa ua hh hu
  obtain ⟨mb,u,v,w⟩ := unit_eq hk hm ka hs
  have big : 4 ≤ m+2 := by
    have b := (size hk hm hh hu hs).1
    exact_mod_cast (show (4:ℝ) ≤ m+2 by linarith only [b])
  have kp : 0 < ((k+1:ℕ):ℝ) := by push_cast;exact hk
  have mp : 0 < ((m+2:ℕ):ℝ) := by push_cast;exact hm
  have f := peak_bound (k+1) (m+2) kp big hh
    (show a=_ by push_cast;exact ka) (show 1-a=_ by push_cast;exact mb) (by push_cast;exact hs)
  have left := edge_bound (k := k) pa pb mp (by push_cast;exact ka) (by push_cast;exact mb)
    rfl (mul_nonneg pb.le hh.le) hh hu (by ring) (by push_cast;exact u)
    (by push_cast;exact v) r.1
  have right := edge_bound (k := m+1) pb pa kp (by push_cast;rw [mb];ring)
    (by push_cast;rw [ka];ring) rfl (mul_nonneg pa.le hh.le) hh hu (by ring)
    (by push_cast;rw [mul_comm _ (a*h),u];ring) (by push_cast;exact w) r.2
  rw [peak_flip] at right
  change edge a (1-a) (a*(3*h)) (k+1) (m+2) +
    edge (1-a) a _ (m+2) (k+1) ≤ _
  apply le_of_mul_le_mul_left _ hh
  linarith only [f,left,right]

theorem exp_check : (244188:ℝ)/1000000 < exp (-(14095/10000)) := by
  rw [exp_neg,lt_inv_comm₀ (by norm_num) (exp_pos _)]
  have j := exp_bound' (by norm_num : (0:ℝ) ≤ 4095/10000)
    (by norm_num) (n := 8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at j
  rw [show (14095:ℝ)/10000=1+819/2000 by norm_num,exp_add]
  exact lt_of_le_of_lt (mul_le_mul exp_one_lt_d9.le j (exp_pos _).le
    (by norm_num)) (by norm_num)

theorem deficit_bound {k m : ℕ} (C : Calibration k m)
    (hh : 0 < h) (hu : h ≤ 1/10000)
    (hs : (k+1:ℝ)*(m+2:ℝ)*h^2=(k+1:ℝ)+(m+2:ℝ)) :
    1515/10000 < h*deficit C.t := by
  have hk : 0 < (k+1:ℝ) := by positivity
  have u := (size hk (by positivity) hh hu hs).2
  have w : 1/(k+1:ℝ) ≤ h/10000 := by
    linarith only [u,mul_le_mul_of_nonneg_left hu hh.le]
  let z := 1515/10000/h
  have s : h*z=1515/10000 := by unfold z;field_simp;ring
  have r : z/(k+1:ℝ) ≤ 1 := by
    rw [← mul_one_div z]
    refine (mul_le_mul_of_nonneg_left w (by unfold z;positivity : 0 ≤ z)).trans ?_
    rw [← mul_div_assoc,mul_comm z h,s]
    norm_num
  have t : 0 < 3*h+3001/1000*h-1/2/(k+1:ℝ) := by
    rw [← mul_one_div (1/2)]
    linarith only [w,hh]
  have e := (moment k m hh hu hs).trans_lt exp_check
  have q : -(14095/10000) ≤ -(1/2)-(3*h+3001/1000*h-1/2/(k+1:ℝ))*z := by
    linarith only [s,show 0 ≤ 1/2/(k+1:ℝ)*z by unfold z;positivity]
  have c := deficit_test C.allocated C.valid C.fit C.pool (Beta.half k m)
    r t (e.trans_le (exp_le_exp.mpr q))
  rw [C.exact_deficit,mul_comm]
  exact (div_lt_iff₀ hh).mp c

end
end Prophet58.Bulk
