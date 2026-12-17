import Prophet58.LayerPay

/-! Lower estimates for a longer law whose integrated quantile nearly
attains its affine envelope at one low and one high probability. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Threshold Set

def weight (r x : ℝ) := r + (1-r)*x

def bill (a r : ℝ) (k b : ℕ) :=
  (k:ℝ)+r*b-((k:ℝ)+b+1)^2*a

variable {F : Law} {p q a r c : ℝ}

theorem idle (f : mean F = 1) (j b : ℕ) :
    (j:ℝ) ≤ online F (j+b) j := by
  induction b with
  | zero => simp [online_full F j j le_rfl, f]
  | succ b ih =>
    cases j with
    | zero => exact_mod_cast online_nonnegative F (0+b.succ) 0
    | succ j =>
      have h := (Threshold.rows F (j+1+b+1) (j+1)).2.2 (j+1+b) (Nat.lt_succ_self _) j (Nat.lt_succ_self _) 0
        (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩)
      simp only [line,mix,zero_mul,sub_zero,one_mul,zero_add] at h
      exact ih.trans (sub_nonneg.mp ((part_range F 0).1.trans h))

theorem step (f : mean F = 1) {x : ℝ} (hx : x ∈ unit) (j b : ℕ)
    {u v : ℝ}
    (h : x+u ≤ integrated F x)
    (hs : (j:ℝ)+v ≤ online F (j+b+1) j) :
    (j:ℝ)+1+(u+x*v) ≤ online F (j+b+1+1) (j+1) := by
  have e := h.trans ((Threshold.rows F (j+b+1+1) (j+1)).2.2 (j+b+1) (Nat.lt_succ_self _) j (Nat.lt_succ_self _) x hx)
  have d := idle f (j+1) b
  rw [show j+1+b=j+b+1 by omega,Nat.cast_succ] at d
  unfold line mix at e
  linarith only [e,mul_le_mul_of_nonneg_left hs hx.1,
    mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hx.2)]

theorem late (f : mean F = 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hq : q ∈ unit) (qt : 1-a ≤ q)
    (price : q+c*(1-2*a) ≤ integrated F q) (j : ℕ) :
    (j:ℝ)+c*bill a r j 0 ≤ online F (j+1) j := by
  induction j with
  | zero =>
    have h := online_nonnegative F 1 0
    simp only [bill,Nat.cast_zero,mul_zero,add_zero,zero_add,one_pow,one_mul,
      zero_sub,mul_neg,Nat.zero_add]
    exact (neg_nonpos.mpr (mul_nonneg hc ha)).trans h
  | succ j ih =>
    have t := step f hq j 0 price ih
    rw [Nat.cast_succ]
    refine le_trans ?_ t
    have s : bill a r j 0 ≤ j := by
      unfold bill
      simp only [Nat.cast_zero,mul_zero,add_zero]
      exact sub_le_self _ (mul_nonneg (sq_nonneg _) ha)
    have z : (1-q)*bill a r j 0 ≤ a*j :=
      (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr hq.2)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [qt]) (by positivity))
    have e : bill a r (j+1) 0 ≤ 1-2*a+q*bill a r j 0 := by
      unfold bill at z ⊢
      push_cast at z ⊢
      linarith only [z,ha,mul_nonneg ha (Nat.cast_nonneg (α := ℝ) j)]
    linarith only [mul_le_mul_of_nonneg_left e hc]

theorem early (f : mean F = 1) {x : ℝ} (hx : x ∈ unit) (j b : ℕ)
    {u v : ℝ} (h : x+u ≤ integrated F x)
    (hr : (j:ℝ)+1+v ≤ online F (j+1+b+1) (j+1)) :
    (j:ℝ)+1+(u+(1-x)*v) ≤ online F (j+1+b+1+1) (j+1) := by
  have e := h.trans ((Threshold.rows F (j+1+b+1+1) (j+1)).2.2 (j+1+b+1) (Nat.lt_succ_self _) j (Nat.lt_succ_self _) x hx)
  have d := idle f j (1+b+1)
  rw [show j+(1+b+1)=j+1+b+1 by omega] at d
  unfold line mix at e
  linarith only [e,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left d hx.1]

theorem run (f : mean F = 1) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : r ≤ 1)
    (hp : p ∈ unit) (ph : p ≤ a)
    (hq : q ∈ unit) (qt : 1-a ≤ q)
    (lo : p+c*(r-a) ≤ integrated F p)
    (hi : q+c*(1-2*a) ≤ integrated F q) (j b : ℕ) :
    (j:ℝ)+1+c*bill a r (j+1) b ≤ online F (j+1+b+1) (j+1) := by
  induction b with
  | zero =>
    simpa only [Nat.add_zero, Nat.cast_succ] using late (r:=r) f ha hc hq qt hi (j+1)
  | succ b ih =>
    refine le_trans ?_ (early f hp j b lo ih)
    have s : bill a r (j+1) b ≤ j+1+(b:ℝ) := by
      unfold bill
      rw [Nat.cast_succ]
      linarith only [mul_nonneg (sq_nonneg ((j:ℝ)+1+b+1)) ha,
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) b)]
    have z : p*bill a r (j+1) b ≤ a*(j+1+(b:ℝ)) :=
      (mul_le_mul_of_nonneg_left s hp.1).trans
        (mul_le_mul_of_nonneg_right ph (by positivity))
    have e : bill a r (j+1) (b+1) ≤ r-a+(1-p)*bill a r (j+1) b := by
      unfold bill at z ⊢
      push_cast at z ⊢
      linarith only [z,ha,mul_nonneg ha (Nat.cast_nonneg (α := ℝ) b),
        mul_nonneg ha (Nat.cast_nonneg (α := ℝ) j)]
    linarith only [mul_le_mul_of_nonneg_left e hc]

end
end Prophet58.CurveTransfer
