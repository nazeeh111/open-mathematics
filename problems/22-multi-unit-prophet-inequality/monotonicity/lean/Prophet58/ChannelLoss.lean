import Prophet58.ChannelRates

/-! Monotonicity of the scalar bounds under an increase in the
number of rejections or a decrease of the selection budget. -/
namespace Prophet58.Channel
noncomputable section
open Real
set_option maxHeartbeats 1300000

variable {m : Meta} {k : ℕ} {K M A B R D : ℝ}

theorem widen (hp : 0 < A) (hU : K ≤ B) (hi : A ≤ M) (l : 0 ≤ K)
    (r : 0 ≤ R) (h : R*(A+B) ≤ A) :
    R*(K+M) ≤ M := by
  have a : R ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h,mul_nonneg r (l.trans hU)]
  linarith only [h,mul_le_mul_of_nonneg_left hU r,
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr a)]

theorem scale_aux (hp : 0 < K) (mp : 0 < M)
    (f : D = √(K*M/(K+M))) : D^2*(K+M) = K*M ∧ D^2 ≤ K := by
  rw [f, sq_sqrt (by positivity)]
  exact ⟨div_mul_cancel₀ _ (by positivity),
    (div_le_iff₀ (by positivity)).mpr
      (by linarith only [sq_nonneg K])⟩

theorem Rates.bounds (r : Rates m) (h : Good m)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high) (hm : (size:ℝ) ≤ M)
    (f : D = √(k*M/(k+M:ℝ))) :
    micro m.sq ≤ mesh k*D ∧ mesh k*D ≤ 1 ∧
    micro m.ex ≤ D/k ∧ D/k ≤ 1/2 ∧ D/M ≤ delta m ∧ micro m.inv ≤ mesh k := by
  have minK : 4 ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k by have := h.lo;omega)
  have hk := (show 0 < 5 by decide).trans_le (h.lo.trans lo)
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have mp := size_pos.trans_le hm
  have u : (k:ℝ) ≤ m.zone.high := Nat.cast_le.mpr hi
  have dp : 0 < D := by rw [f];positivity
  have hp := mesh_pos hk
  obtain ⟨q,e⟩ := scale_aux kp mp f
  have g : (mesh k*D)^2*((k:ℝ)+M)=M := by
    rw [mul_pow,mul_assoc,q,← mul_assoc,mul_comm _ (k:ℝ),mesh_sq hk,one_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (add_pos kp mp)
    rw [g]
    exact widen size_pos u hm kp.le (sq_nonneg _) r.factor
  · apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ (add_pos kp mp)
    rw [g,one_pow,one_mul]
    exact le_add_of_nonneg_left kp.le
  · rw [le_div_iff₀ kp]
    apply le_of_sq_le_sq _ dp.le
    apply le_of_mul_le_mul_right _ (add_pos kp mp)
    rw [q,mul_pow]
    have l := widen size_pos u hm kp.le
      (mul_nonneg (sq_nonneg _) (kp.le.trans u)) r.lower
    have a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left u (sq_nonneg (micro m.ex))) (add_nonneg kp.le mp.le)
    linarith only [mul_le_mul_of_nonneg_left (a.trans l) kp.le]
  · rw [div_le_iff₀ kp]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [e,mul_nonneg kp.le (sub_nonneg.mpr minK)]
  · have y : D ≤ (m.cap:ℝ) :=
      le_of_sq_le_sq (e.trans (u.trans (by exact_mod_cast h.cap))) (Nat.cast_nonneg _)
    have d : delta m = (m.cap:ℝ)/size := by
      norm_num [delta,micro,S,size]
      ring
    rw [d]
    exact (div_le_div_of_nonneg_right y mp.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) size_pos hm)
  · apply le_of_sq_le_sq _ hp.le
    apply le_of_mul_le_mul_left _ kp
    rw [mesh_sq hk,mul_comm]
    exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans r.inverse

theorem Rates.loss_bound (r : Rates m) (h : Good m)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high) (hm : (size:ℝ) ≤ M) :
    micro m.loss ≤ mesh k * Moment.estimate k M := by
  let D := √((k:ℝ)*M/(k+M))
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr ((show 0 < 5 by decide).trans_le (h.lo.trans lo))
  have mp := size_pos.trans_le hm
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨a,_,b,v,c,_⟩ := r.bounds h lo hi hm (D:=D) rfl
  have n := target_nonneg (show 0 ≤ delta m from micro_nn _) r.maxD (micro_nn m.ex) (b.trans v)
  have e := target_mono (div_nonneg dp.le mp.le) (div_nonneg dp.le kp.le) c b r.maxD v
  unfold Moment.estimate
  rw [← mul_assoc]
  exact r.target.trans (mul_le_mul a e n ((micro_nn _).trans a))

theorem Rates.rate_bound {i n : ℕ} (r : Rates m) (h : Good m)
    (lo : m.zone.low ≤ i+1) (hi : i+1 ≤ m.zone.high) (hm : size ≤ n+2)
    (C : Calibration i n)
    (l : micro m.loss < mesh (i+1) * deficit C.t) :
    val (i+1) (i+n+3) ≤ micro m.rate := by
  have cm : (size:ℝ) ≤ n+2 := by exact_mod_cast hm
  have p := (show 0 < 5 by decide).trans_le (h.lo.trans lo)
  have j := (r.bounds h lo hi cm rfl).2.2.2.2.2
  have b := mul_le_mul l.le j (micro_nn _) ((micro_nn _).trans l.le)
  rw [C.exact_deficit] at b
  have sq := mesh_sq p
  rw [Nat.cast_succ] at sq
  have e : mesh (i+1)*(((i:ℝ)+1)*(1-val (i+1) (i+n+3)))*mesh (i+1) =
      1-val (i+1) (i+n+3) := by
    calc
      _ = ((i+1:ℝ)*mesh (i+1)^2)*(1-val (i+1) (i+n+3)) := by ring
      _ = _ := by rw [sq,one_mul]
  rw [e] at b
  linarith only [b,r.rate]

end
end Prophet58.Channel
