import Prophet58.AffineJump
import Prophet58.ChannelYoung
import Prophet58.PairJump

/-! We evaluate a proposed jump at the pass child. The smallest
coordinate of a whole block and the largest allowed pass budget
give a bound for all the visits assigned to it. -/
namespace Prophet58.Support
open Channel Set Affine

/-- b0 is a certified lower bound on the feedback coordinate, in
millionths. The jump g is in the same units. The cases at either
end are handled without division. -/
def jumpOK (L b0 g : ℕ) : Bool :=
  if S ≤ g then true else
  decide (1 ≤ L ∧ 0 < b0 ∧ g < S ∧
    (S+b0-g)^(L+1) * L^L ≤ (L+1)^(L+1) * S * b0^L)

noncomputable section
set_option maxHeartbeats 1600000

variable {L b0 g m : ℕ} {w : ℝ}

theorem rectangle_guard (h : jumpOK L b0 g = true) (hg : g < S) :
    Affine.guard (L+1) 0 (1+b0/(S:ℝ)) (g/(S:ℝ)) := by
  rw [jumpOK,if_neg (not_le.mpr hg),decide_eq_true_eq] at h
  obtain ⟨l,b,_,t⟩ := h
  have sp := S_pos
  have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr l
  have bp : 0 < (b0:ℝ) := Nat.cast_pos.mpr b
  have gp : (g:ℝ) < S := Nat.cast_lt.mpr hg
  have rp : 0 < (S:ℝ)+b0-g := by linarith only [bp,gp]
  let u := ((S:ℝ)+b0-g)/((L+1:ℝ)*S)
  let v := (b0:ℝ)/(L*S:ℝ)
  have a : 0 < u := div_pos rp (by positivity)
  have c : 0 ≤ v := by unfold v; positivity
  have d : ((L:ℝ)+1)*u=1+b0/(S:ℝ)-(1-0)*(g/(S:ℝ)) := by
    unfold u
    field_simp
    ring
  have e : (L:ℝ)*v=1+b0/(S:ℝ)-1+0*(g/(S:ℝ)) := by
    unfold v
    field_simp
    ring
  refine Affine.origin L (by positivity) a c d e ?_
  have j := (Nat.cast_le (α:=ℝ)).mpr t
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : g ≤ S+b0),Nat.cast_add,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow] at j
  rw [show u=((S:ℝ)+b0-g)/((L+1:ℝ)*S) by rfl,
    show v=(b0:ℝ)/(L*S:ℝ) by rfl,
    div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_pow,mul_pow,
    pow_succ (S:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right j (pow_nonneg sp.le L)]

theorem jump_bound (ok : jumpOK L b0 g = true) (limit : m+2 ≤ L+1)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2)
    (base : S ≤ g ∨ b0/(S:ℝ) ≤ feedback m w) :
    1+feedback m w-w ≤ g/(S:ℝ) := by
  obtain ⟨d,hd,eq,step⟩ := Pair.chart m wl wh
  rcases le_or_gt S g with e|e
  · have h : 1 ≤ (g:ℝ)/S := (one_le_div S_pos).mpr (Nat.cast_le.mpr e)
    have v := pow_le_pow_of_le_one hd.1 hd.2 (show m+1 ≤ m+2 by omega)
    rw [step,eq]
    linarith only [h,mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ m+1 by positivity),
      pow_nonneg hd.1 (m+1)]
  have y := (base.resolve_left (not_le.mpr e))
  have high : 1+b0/(S:ℝ) ≤ 1+feedback m w := add_le_add le_rfl y
  have bound := (rectangle_guard ok e).expand limit high (le_refl 0)
  have pos : 0 < d := by
    rcases hd.1.eq_or_lt with u|u
    · rw [jumpOK,if_neg (not_le.mpr e),decide_eq_true_eq] at ok
      have p := div_pos (show 0 < (b0:ℝ) by exact_mod_cast ok.2.1) S_pos
      rw [step,← u,zero_pow (by omega : m+2 ≠ 0),mul_zero] at y
      exact (not_lt_of_ge y p).elim
    exact u
  have t : feedback m w = d*w-d^(m+2) := by
    rw [step,eq,pow_succ d (m+1)]
    ring
  apply le_of_mul_le_mul_left _ pos
  linarith only [bound.2 d hd,t]

end
end Prophet58.Support

