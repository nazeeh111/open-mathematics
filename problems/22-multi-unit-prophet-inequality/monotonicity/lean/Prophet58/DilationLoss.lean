import Prophet58.DilationRates

/-! Uniformity over all larger rejection budgets and over a
subinterval of one table's selection band. -/
namespace Prophet58.Dilation
noncomputable section
open Real Channel
set_option maxHeartbeats 1400000

variable {z : Slower} {k : ℕ} {D M : ℝ}

theorem LossRates.bounds (r : LossRates z)
    (lo : z.l ≤ k) (hi : k ≤ z.u) (hm : (z.B:ℝ) ≤ M)
    (f : D = √(k*M/(k+M:ℝ))) :
    micro z.sq ≤ mesh k*D ∧ mesh k*D ≤ 1 ∧
    micro z.ex ≤ D/k ∧ D/k ≤ 1/2 ∧ D/M ≤ micro z.d ∧ micro z.inv ≤ mesh k := by
  have minK : 4 ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k by have := r.lo;omega)
  have hk := (show 0 < 5 by decide).trans_le (r.lo.trans lo)
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have mp := r.bp.trans_le hm
  have u : (k:ℝ) ≤ z.u := Nat.cast_le.mpr hi
  have dp : 0 < D := by rw [f];positivity
  have hp := mesh_pos hk
  obtain ⟨q,e⟩ := scale_aux kp mp f
  have g : (mesh k*D)^2*((k:ℝ)+M)=M := by
    rw [mul_pow,mul_assoc,q,← mul_assoc,mul_comm _ (k:ℝ),mesh_sq hk,one_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (add_pos kp mp)
    rw [g]
    exact widen r.bp u hm kp.le (sq_nonneg _) r.factor
  · apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ (add_pos kp mp)
    rw [g,one_pow,one_mul]
    exact le_add_of_nonneg_left kp.le
  · rw [le_div_iff₀ kp]
    apply le_of_sq_le_sq _ dp.le
    apply le_of_mul_le_mul_right _ (add_pos kp mp)
    rw [q,mul_pow]
    have l := widen r.bp u hm kp.le
      (mul_nonneg (sq_nonneg _) (kp.le.trans u)) r.lower
    have a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left u (sq_nonneg (micro z.ex))) (add_nonneg kp.le mp.le)
    linarith only [mul_le_mul_of_nonneg_left (a.trans l) kp.le]
  · rw [div_le_iff₀ kp]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [e,mul_nonneg kp.le (sub_nonneg.mpr minK)]
  · have y : D ≤ (z.radius:ℝ) :=
      le_of_sq_le_sq (e.trans (u.trans (by exact_mod_cast r.cap))) (Nat.cast_nonneg _)
    exact (div_le_div_of_nonneg_right y mp.le).trans
      ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) r.bp hm).trans r.smallest)
  · apply le_of_sq_le_sq _ hp.le
    apply le_of_mul_le_mul_left _ kp
    rw [mesh_sq hk,mul_comm]
    exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans r.inverse

theorem LossRates.loss_bound (r : LossRates z)
    (lo : z.l ≤ k) (hi : k ≤ z.u) (hm : (z.B:ℝ) ≤ M) :
    micro z.loss ≤ mesh k * Moment.estimate k M := by
  let D := √((k:ℝ)*M/(k+M))
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr ((show 0 < 5 by decide).trans_le (r.lo.trans lo))
  have mp := r.bp.trans_le hm
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨a,_,b,v,c,_⟩ := r.bounds lo hi hm (D:=D) rfl
  have n := target_nonneg (show 0 ≤ micro z.d from micro_nn _) r.maxD (micro_nn z.ex) (b.trans v)
  have e := target_mono (div_nonneg dp.le mp.le) (div_nonneg dp.le kp.le) c b r.maxD v
  unfold Moment.estimate
  rw [← mul_assoc]
  exact r.target.trans (mul_le_mul a e n ((micro_nn _).trans a))

theorem LossRates.rate_bound {i n : ℕ} (r : LossRates z)
    (lo : z.l ≤ i+1) (hi : i+1 ≤ z.u) (hm : z.B ≤ n+2)
    (C : Calibration i n)
    (l : micro z.loss < mesh (i+1) * deficit C.t) :
    val (i+1) (i+n+3) ≤ micro z.rate := by
  have cm : (z.B:ℝ) ≤ n+2 := by exact_mod_cast hm
  have p := (show 0 < 5 by decide).trans_le (r.lo.trans lo)
  have j := (r.bounds lo hi cm rfl).2.2.2.2.2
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
end Prophet58.Dilation
