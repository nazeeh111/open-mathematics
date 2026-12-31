import Comparison.Support

/-! A family of one-variable functions is enough for all selection
probabilities, all decision histories and all budgets of selections.
The charge is paid only at live interior decisions. -/
namespace Prophet58.Support
noncomputable section
open Channel
set_option maxHeartbeats 1150000

def pos (h : ℝ) (b : ℕ) (y : ℝ) := h * (y-b)

structure Bound (k m j : ℕ) (h μ : ℝ) (W : ℕ → ℝ → ℝ) : Prop where
  scale : 0 < h
  free : 0 ≤ μ
  nonneg : ∀ b x, 0 ≤ W b x
  ends : ∀ x, x ≤ W 0 x
  shape : ∀ b, Supported (W b)
  check : ∀ b, b < m+2 → ∀ w : ℝ, 0 ≤ w → w ≤ (m:ℝ)+2 →
    ∃ z, h*(1+feedback m w-w) ≤ z ∧
      Test (k+1) (m+2) μ j (W b) (W (b+1)) (Support.pos h b (feedback m w)) z

variable {j k m : ℕ} {h μ : ℝ} {W : ℕ → ℝ → ℝ}

def price (k m j : ℕ) (h μ : ℝ) (p : ℝ) :=
  factor (k+1) (m+2) μ j * pay j p / h

theorem Bound.tree (d : Bound k m j h μ W) (q : ℝ) (hq : q < 1) :
    Envelope (m+2) q (feedback m) (price k m j h μ)
      (fun b y => W b (pos h b y) / h) := by
  have hp := d.scale
  refine ⟨fun b y _ _ => div_nonneg (d.nonneg b _) hp.le,?_,?_,?_⟩
  · intro y _ _
    rw [le_div_iff₀ hp,mul_comm]
    simpa only [Support.pos,Nat.cast_zero,sub_zero] using d.ends (h*y)
  · intro p hl hu
    have hp1 : p < 1 := by
      exact hu.trans_lt hq
    have f := sub_pos.mpr hp1
    have mp := d.free
    unfold Support.price factor pay odds
    positivity
  intro b p w hb pl _ ph wl wh _ _ _
  have bn : b+1 ≤ m+2 := by exact_mod_cast hb
  obtain ⟨z,g,a⟩ := d.check b bn w wl wh
  have jump := mul_nonneg hp.le (Pair.jump wl wh)
  have step := a.move (d.shape _) (by positivity) (by positivity) pl ph jump g
  have sel : pos h (b+1) w = pos h b (feedback m w) - h*(1+feedback m w-w) := by
    unfold pos
    rw [Nat.cast_succ]
    ring
  have prior : pos h (b+1) (req p w (feedback m w)) =
      pos h b (feedback m w) - p*(h*(1+feedback m w-w)) := by
    unfold pos
    rw [Nat.cast_succ,req_right]
    ring
  rw [sel,prior]
  unfold Support.price mix
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right step hp.le

theorem total_price (k m j : ℕ) (h μ : ℝ) (t : Tree) :
    sumFee (price k m j h μ) t =
      factor (k+1) (m+2) μ j * sumFee (pay j) t / h := by
  induction t with
  | full | forced => simp [sumFee]
  | step p w z a b f g =>
    rw [sumFee,sumFee,f,g]
    unfold price mix
    ring

theorem Bound.cost (d : Bound k m j h μ W) (C : Calibration k m) (deg : j ≤ m+1) :
    h * Prophet58.cost (m+2) C.t ≤ W (m+2) 0 +
      factor (k+1) (m+2) μ j * (val (k+1) (k+m+3) * moment k m j) := by
  have hp := d.scale
  have he := cost_le (d.tree C.p C.support.2) C.valid
    (by push_cast; exact le_rfl)
  have a : pos h (m+2) (m+2) = 0 := by simp [pos]
  rw [a,total_price,← add_div,le_div_iff₀ hp,mul_comm _ h] at he
  have u := d.free
  have y : 0 ≤ factor (k+1) (m+2) μ j := by unfold factor; positivity
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pay_bound C deg) y))

end
end Prophet58.Support


