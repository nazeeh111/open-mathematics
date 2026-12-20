import Prophet58.ChannelRange
import Prophet58.ChannelBill
import Prophet58.MomentLoss

/-! The scalar decisions accompanying a space-time table. -/
namespace Prophet58.Channel
noncomputable section
set_option maxHeartbeats 1400000

def micro (a : ℕ) := (a:ℝ)/S
def delta (m : Meta) := micro (8*m.cap)

theorem micro_nn (n : ℕ) : 0 ≤ micro n := div_nonneg (Nat.cast_nonneg _) S_pos.le
theorem size_pos : 0 < (size:ℝ) := by norm_num [size]

structure Rates (m : Meta) : Prop where
  factor : (micro m.sq)^2*((size:ℝ)+m.zone.high) ≤ size
  lower : (micro m.ex)^2*m.zone.high*((size:ℝ)+m.zone.high) ≤ size
  inverse : (micro m.inv)^2*m.zone.high ≤ 1
  maxD : delta m ≤ 1
  target : micro m.loss ≤ micro m.sq * Moment.target (delta m) (micro m.ex)
  rate : 1 ≤ micro m.rate + micro m.loss * micro m.inv
  charge : weight m.mu * quotient m.zone.low (m.j+1) ≤ micro m.bill
  comparison : 1/500+micro m.height+micro m.slope/size+micro m.rate*micro m.bill ≤ micro m.loss

variable {m : Meta}

private theorem normalized_charge (h : Good m)
    (r : S*m.mu*riseTop m.zone.low (m.j+1) ≤ m.bill*priceUnit*riseBase m.zone.low (m.j+1)) :
    weight m.mu * quotient m.zone.low (m.j+1) ≤ micro m.bill := by
  have p := (show 0 < 5 by decide).trans_le h.lo
  have f := (Nat.cast_le (α:=ℝ)).mpr r
  push_cast at f
  have y := (Nat.cast_pos (α:=ℝ)).mpr (base_pos p h.deg)
  have v := S_pos
  have u := unit_pos
  rw [weight,quotient,micro,div_mul_div_comm,div_le_div_iff₀ (mul_pos u y) v]
  linarith only [f]

theorem rates (ok : m.ok = true) : Rates m := by
  have h := good ok
  simp only [Meta.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,_,e,f,g,j⟩,_⟩ := ok
  have r := (Nat.cast_le (α:=ℝ)).mpr a
  have s := (Nat.cast_le (α:=ℝ)).mpr b
  have t := (Nat.cast_le (α:=ℝ)).mpr c
  have u := (Nat.cast_le (α:=ℝ)).mpr e
  have v := (Nat.cast_le (α:=ℝ)).mpr f
  have j' := (Nat.cast_le (α:=ℝ)).mpr j
  rw [show S/500=2000 by decide] at j'
  push_cast at r s t u v j'
  refine ⟨?_,?_,?_,(div_le_one S_pos).mpr (Nat.cast_le.mpr d),?_,?_,
    normalized_charge h g,?_⟩
  · norm_num [S,micro] at r ⊢
    linarith only [r]
  · norm_num [S,micro] at s ⊢
    linarith only [s]
  · norm_num [S,micro] at t ⊢
    linarith only [t]
  · norm_num [S,micro,delta,Moment.target] at u ⊢
    linarith only [u]
  · norm_num [S,micro] at v ⊢
    linarith only [v]
  · norm_num [S,micro,size] at j' ⊢
    linarith only [j']

theorem target_mono {d e a b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : d ≤ a) (hb : b ≤ e) (hu : a ≤ 1) (hv : e ≤ 1/2) :
    Moment.target a b ≤ Moment.target d e := by
  have down : Moment.target a e ≤ Moment.target d e := by
    unfold Moment.target
    linarith only [mul_le_mul_of_nonneg_right ha he,
      mul_self_le_mul_self hd ha]
  apply le_trans _ down
  unfold Moment.target
  have r := sub_nonneg.mpr hb
  linarith only [mul_nonneg r (sub_nonneg.mpr hu),
    mul_nonneg r (show 0 ≤ 1-e-b by linarith only [hv,hb]),r]

theorem target_nonneg {d e : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (he : 0 ≤ e) (hv : e ≤ 1/2) : 0 ≤ Moment.target d e :=
  le_trans (by norm_num [Moment.target] : (0:ℝ) ≤ Moment.target 1 0)
    (target_mono hd he hu he le_rfl hv)

end
end Prophet58.Channel
