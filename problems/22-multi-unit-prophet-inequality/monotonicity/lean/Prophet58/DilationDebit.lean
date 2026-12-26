import Prophet58.DilationCost

/-! Uniform rescaling bound before any new scalar estimates. -/
namespace Prophet58.Dilation
noncomputable section
open Channel Set
set_option maxHeartbeats 1500000

variable {m : Meta} {k n : ℕ} {F : ℝ → Face} {u v : ℝ}

theorem raw_cost (w : Walk m (k+1) F) (h : Good m)
    (a : Shift m (k+1) (n+2:ℝ) u v) (C : Calibration k n) :
    v*(mesh (k+1)*cost (n+2) C.t) ≤
      micro m.height + micro m.slope / span u (n+2) +
        weight m.mu * (coeff (k+1) (span u (n+2)) m.j * sumFee (pay m.j) C.t) := by
  have hk := Nat.succ_pos k
  have mp : 0 < (n:ℝ)+2 := by positivity
  have mh := mp.trans_le (a.length mp)
  have e := envelope w h hk a C.support.2
  have b := cost_le e C.valid (by push_cast; exact le_rfl)
  have p := mul_pos (factor_pos h hk) a.space.1
  have t : ((n:ℝ)+2) / span u (n+2) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg mp.le mh.le,(div_le_one mh).mpr (a.length mp)⟩
  have f : point m (k+1) v (n+2) (n+2) = Channel.center m := by
    rw [point,sub_self,mul_zero,add_zero]
  unfold value debit at b
  rw [charge_sum,Nat.cast_add,Nat.cast_ofNat,if_pos le_rfl,f,
      ← add_div,le_div_iff₀ p] at b
  apply le_of_mul_le_mul_left _ h.scale
  unfold factor Channel.charge at b
  rw [Nat.cast_succ] at b
  linarith only [start_le w hk mh t,b]

theorem adjusted {K M : ℝ} (p : 0 < K) (y : 0 < M) (z : u < 1) (j : ℕ) :
    coeff K (span u M) j = (1/(1-u))^j * coeff K M j := by
  have d := sub_pos.mpr z
  unfold coeff span
  simp only [pow_succ,div_pow,one_pow]
  field_simp
  ring

end
end Prophet58.Dilation
