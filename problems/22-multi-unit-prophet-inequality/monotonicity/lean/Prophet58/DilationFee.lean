import Prophet58.DilationDebit
import Prophet58.DilationAdjust

/-! The change in the power charge due to the slower clock. -/
namespace Prophet58.Dilation
noncomputable section
open Channel
set_option maxHeartbeats 1400000

variable {m : Meta} {z : Slower} {k n : ℕ}

theorem Checks.price_bound (r : Checks z m) (h : Good m) :
    weight m.mu * ((1/(1-micro z.eps))^m.j * price z.B z.l (m.j+1))
      ≤ micro z.bill := by
  have b := (by decide : 0 < 5).trans_le (h.lo.trans r.lo)
  have q : 0 < (lower z.B z.l (m.j+1):ℝ) := Nat.cast_pos.mpr (base_pos b r.degree)
  have t : (z.eps:ℝ) < S := Nat.cast_lt.mpr r.short
  have a := S_pos
  have y := unit_pos
  have d := sub_pos.mpr t
  have l := (Nat.cast_le (α:=ℝ)).mpr r.power
  push_cast [Nat.cast_sub r.short.le] at l
  have eq : 1/(1-micro z.eps) = (S:ℝ)/(S-z.eps:ℝ) := by
    rw [micro,one_sub_div a.ne',one_div,inv_div]
  rw [eq,weight,price,micro,div_pow,div_mul_div_comm,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) a]
  rw [pow_succ] at l
  linarith only [l]

theorem Checks.fee (r : Checks z m) (h : Good m)
    (lo : z.l ≤ k+1) (hm : z.B ≤ n+2) (C : Calibration k n)
    (p : val (k+1) (k+n+3) ≤ micro z.rate) :
    weight m.mu * (coeff (k+1) (span (micro z.eps) (n+2)) m.j * sumFee (pay m.j) C.t)
      ≤ micro z.rate * micro z.bill := by
  have b := (by decide : 0 < 5).trans_le (h.lo.trans r.lo)
  have a : micro z.eps < 1 := (div_lt_one S_pos).mpr (Nat.cast_lt.mpr r.short)
  have t := bill C b lo hm r.degree
  have un : 0 ≤ price z.B z.l (m.j+1) := by unfold price; positivity
  have g := sub_pos.mpr a
  have e := (mul_le_mul_of_nonneg_right p un)
  rw [adjusted (by positivity) (by positivity) a, mul_assoc ((1/(1-micro z.eps))^m.j)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (t.trans e) (by positivity)) (weight_nn _)).trans
  rw [mul_left_comm _ (micro z.rate),mul_left_comm _ (micro z.rate)]
  exact mul_le_mul_of_nonneg_left (r.price_bound h) (micro_nn _)

theorem Checks.final (r : Checks z m) (h : Good m) :
    micro z.rho * (1/10000) + micro m.height + micro m.slope/z.B +
      micro z.rate*micro z.bill ≤ micro z.rho * micro z.loss := by
  have g := (Nat.cast_le (α:=ℝ)).mpr r.cost
  push_cast at g
  apply le_of_mul_le_mul_right _ (r.prices h).bp
  rw [add_mul,add_mul,div_mul_cancel₀ _ (r.prices h).bp.ne']
  norm_num [micro,S] at g ⊢
  linarith only [g]

end
end Prophet58.Dilation
