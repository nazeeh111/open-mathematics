import Prophet58.Ternary
import Mathlib.Data.Nat.Choose.Basic

/-! Shortfall of a capped binomial count. Factoring off its order
of vanishing at a deterministic draw gives a polynomial continuous
at zero, with leading coefficient an ordinary binomial coefficient. -/
namespace Prophet58.Match
noncomputable section
open Real Set

def miss (j b : ℕ) (x : ℝ) := (j:ℝ)-Beta.capped (1-x) (j+b) j
def coef (j b : ℕ) : ℝ := ((j+b).choose (b+1):ℝ)

def poly : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 0
  | j+1,0,_ => (j:ℝ)+1
  | j+1,b+1,x => (1-x)*poly j (b+1) x+poly (j+1) b x
termination_by j b _ => j+b

theorem nil (b : ℕ) (x : ℝ) : miss 0 b x = 0 := by
  cases b <;> simp [miss,Beta.capped]

theorem full (j : ℕ) (x : ℝ) : miss j 0 x = j*x := by
  rw [miss,Nat.add_zero,Beta.enough _ _ _ le_rfl]
  ring

theorem more (j b : ℕ) (x : ℝ) : miss (j+1) (b+1) x =
    (1-x)*miss j (b+1) x + x*miss (j+1) b x := by
  unfold miss
  rw [Nat.add_succ (j+1) b,Beta.capped,show j+1+b=j+(b+1) by omega,Nat.cast_succ]
  ring

theorem coef_zero (b : ℕ) : coef 0 b = 0 := by
  rw [coef,zero_add,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b),Nat.cast_zero]

theorem coef_full (j : ℕ) : coef j 0 = (j:ℝ) := by simp [coef]

theorem coef_step (j b : ℕ) : coef (j+1) (b+1) = coef j (b+1)+coef (j+1) b := by
  unfold coef
  rw [Nat.add_succ (j+1),Nat.choose_succ_succ,Nat.cast_add,
    show j+1+b=j+(b+1) by omega,add_comm]

theorem coef_pos (j b : ℕ) (hj : 0 < j) : 0 < coef j b :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem factor (j b : ℕ) (x : ℝ) :
    miss j b x = x^(b+1)*poly j b x := by
  induction j generalizing b with
  | zero => rw [nil,poly,mul_zero]
  | succ j hj =>
    induction b with
    | zero => rw [poly,full,Nat.cast_succ,pow_one,mul_comm]
    | succ b hb =>
      rw [more,hj,hb,poly,pow_succ x (b+1)]
      ring

theorem leading (j b : ℕ) : poly j b 0 = coef j b := by
  induction j generalizing b with
  | zero => rw [poly,coef_zero]
  | succ j hj =>
    induction b with
    | zero => rw [poly,coef_full,Nat.cast_succ]
    | succ b hb => rw [poly,hj,hb,coef_step,sub_zero,one_mul]

theorem poly_cont (j b : ℕ) : Continuous (poly j b) := by
  induction j generalizing b with
  | zero =>
    simp only [show poly 0 b = fun _ => 0 from funext fun _ => by rw [poly]]
    exact continuous_const
  | succ j hj =>
    induction b with
    | zero =>
      rw [show poly (j+1) 0 = fun _ => (j:ℝ)+1 from funext fun _ => by rw [poly]]
      exact continuous_const
    | succ b hb =>
      rw [show poly (j+1) (b+1) = fun x => (1-x)*poly j (b+1) x+poly (j+1) b x
        from funext fun _ => by rw [poly]]
      exact ((continuous_const.sub continuous_id').mul (hj (b+1))).add hb

theorem poly_range {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (j b : ℕ) :
    0 ≤ poly j b x ∧ poly j b x ≤ coef j b := by
  induction j generalizing b with
  | zero => rw [poly,coef_zero];exact ⟨le_rfl,le_rfl⟩
  | succ j hj =>
    induction b with
    | zero =>
      rw [poly,coef_full,Nat.cast_succ]
      exact ⟨by positivity,le_rfl⟩
    | succ b hb =>
      rw [poly,coef_step]
      have e := hj (b+1)
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu) e.1) hb.1,add_le_add ?_ hb.2⟩
      exact (mul_le_of_le_one_left e.1 (sub_le_self _ hx)).trans e.2

theorem upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (j b : ℕ) :
    miss j b x ≤ coef j b*x^(b+1) := by
  rw [factor,mul_comm]
  exact mul_le_mul_of_nonneg_right (poly_range hx hu j b).2 (pow_nonneg hx _)

theorem miss_cont (j b : ℕ) : Continuous (miss j b) := by
  rw [show miss j b = fun x => x^(b+1)*poly j b x from funext (factor j b)]
  exact (continuous_id'.pow _).mul (poly_cont j b)

end
end Prophet58.Match
