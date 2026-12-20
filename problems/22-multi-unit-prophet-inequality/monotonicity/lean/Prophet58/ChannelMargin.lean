import Prophet58.ChannelEnvelope
import Prophet58.ChannelLoss

/-! Compare the cost of the same tree with its stopped loss. -/
namespace Prophet58.Channel
noncomputable section
open Real
set_option maxHeartbeats 1500000

variable {m : Meta} {k n : ℕ} {F : ℝ → Face}

theorem Walk.root (w : Walk m k F) (h : Good m) {M : ℝ} (hm : (size:ℝ) ≤ M) :
    amount (F 1) M (center m) ≤
      m.zone.scaleX*(micro m.height+micro m.slope/size) := by
  have d := w.endValue
  have p := h.scale
  rw [mul_add,← mul_div_assoc m.zone.scaleX]
  exact add_le_add d.2.1
    ((div_le_div_of_nonneg_right d.2.2 (size_pos.trans_le hm).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg p.le (micro_nn _)) size_pos hm))

theorem Walk.cost (w : Walk m (k+1) F) (h : Good m)
    (lo : m.zone.low ≤ k+1) (hi : k+1 ≤ m.zone.high) (hm : size ≤ n+2)
    (C : Calibration k n) :
    mesh (k+1)*Prophet58.cost (n+2) C.t ≤
      micro m.height+micro m.slope/size+
        weight m.mu * (coeff (k+1) (n+2) m.j * sumFee (pay m.j) C.t) := by
  have mp : 0 < (n:ℝ)+2 := by positivity
  have e := w.envelope h lo hi hm C.support.2
  have b := cost_le e C.valid (by push_cast;exact le_rfl)
  have q : (size:ℝ) ≤ n+2 := by exact_mod_cast hm
  have p := factor_pos h (Nat.succ_pos k)
  have f : position m (k+1) (n+2) (n+2) = center m := by
    rw [position,sub_self,mul_zero,mul_zero,add_zero];rfl
  unfold value debit at b
  rw [charge_sum,Nat.cast_add,Nat.cast_ofNat,if_pos le_rfl,div_self mp.ne',f,
    ← add_div,le_div_iff₀ p] at b
  apply le_of_mul_le_mul_left _ h.scale
  unfold factor charge at b
  rw [Nat.cast_succ] at b
  linarith only [w.root h q,b]

theorem Rates.fees (r : Rates m) (h : Good m)
    (lo : m.zone.low ≤ k+1) (hm : size ≤ n+2) (C : Calibration k n)
    (p : val (k+1) (k+n+3) ≤ micro m.rate) :
    weight m.mu * (coeff (k+1) (n+2) m.j * sumFee (pay m.j) C.t) ≤
       micro m.rate * micro m.bill := by
  have l := (show 0 < 5 by decide).trans_le h.lo
  have y := mul_le_mul_of_nonneg_left (bill C l lo hm h.deg) (weight_nn m.mu)
  have x : 0 ≤ quotient m.zone.low (m.j+1) := by unfold quotient;positivity
  exact y.trans (by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right p (mul_nonneg (weight_nn _) x)).trans
      (mul_le_mul_of_nonneg_left r.charge (micro_nn _)))

theorem table_margin (grid : Moment.Jet.cover 8 0 0 2 = true)
    {b : Table} (ok : b.valid = true)
    (lo : b.meta.zone.low ≤ k+1) (hi : k+1 ≤ b.meta.zone.high)
    (hm : size ≤ n+2) (C : Calibration k n) :
    Prophet58.scale k n/500 < deficit C.t - cost (n+2) C.t := by
  have t : b.meta.ok = true := by
    simp only [Table.valid,Bool.and_eq_true] at ok
    exact ok.1.1.1.1
  have h := good t
  have r := rates t
  have q : (size:ℝ) ≤ n+2 := by exact_mod_cast hm
  have d := r.loss_bound h lo hi q
  have a : 4 ≤ k+1 := by have := h.lo; omega
  have v : 4 ≤ n+2 := by unfold size at hm;omega
  have p := mesh_pos (Nat.succ_pos k)
  have c := Moment.estimate_bound grid a v C
  rw [Nat.cast_succ] at d
  have l := d.trans_lt (mul_lt_mul_of_pos_left c p)
  have u := r.rate_bound h lo hi hm C l
  obtain ⟨F,w⟩ := Table.walk ok lo hi
  have z := (w.cost h lo hi hm C).trans
    (add_le_add le_rfl (r.fees h lo hm C u))
  have eq : Prophet58.scale k n =
      √(((↑(k+1:ℕ):ℝ))*((n:ℝ)+2)/(↑(k+1:ℕ)+(n+2:ℝ))) := by
    rw [Nat.cast_succ,show (k:ℝ)+1+(n+2)=k+n+3 by ring]
    rfl
  have f := (r.bounds h lo hi q eq).2.1
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [l,z,f,r.comparison]

end
end Prophet58.Channel
