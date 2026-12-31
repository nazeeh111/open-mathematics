import Comparison.Bound

/-!
In this comparison time is y, the mass still awaiting deletion, measured
in units of one pass. The reference time at a decision is w, the time
at its selection child. The pass child lies earlier and the parent
lies later. A lower line only has to be a support at the parent.
-/
namespace Prophet58.Support.Sweep
open Channel
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

def line (q A r x : ℝ) := A+(x-q)*r

variable {p u v w x y z K M μ h q A B a t D : ℝ} {k m j : ℕ}
  {W : ℝ → ℝ → ℝ}

/-- The split tests have no divisions by g or 1-g. Thus either
interval may have length zero. -/
structure Test (K M μ : ℝ) (j : ℕ) (h : ℝ) (W : ℝ → ℝ → ℝ)
    (w z p x q A a D : ℝ) : Prop where
  price : M*(W w x - line q A a x) + M/K*odds p*K *
      (W w (x-h*(1+z-w)) - line q A a (x-h*(1+z-w))) ≤
      D + μ*(M/K*odds p)^(j+1)
  back : (w-z)*D ≤ M*(W w x - W z x)
  front : let y := req p w z
          let r := x - p*(h*(1+z-w))
          (y-w)*D ≤ M*(W y r - line q A a r)

theorem Test.step (f : Test K M μ j h W w z p x q A a D)
    (kp : 0 < K) (mp : 0 < M) (pu : p < 1) :
    mix p (W w (x-h*(1+z-w))) (W z x) ≤
      W (req p w z) (x-p*(h*(1+z-w))) + factor K M μ j * pay j p := by
  have hp := sub_pos.mpr pu
  have c : (1-p)/M*(M/K*odds p*K)=p := by
    unfold odds
    field_simp
    ring
  have e : (1-p)/M * (μ*(M/K*odds p)^(j+1)) = factor K M μ j * pay j p := by
    rw [factor,pay,mul_pow]
    ring
  have u := mul_le_mul_of_nonneg_left f.price (div_pos hp mp).le
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ mp.ne',← mul_assoc _ (M/K*odds p*K),c,
    mul_add ((1-p)/M) D,e] at u
  have b := mul_le_mul_of_nonneg_left f.back hp.le
  have t := f.front
  dsimp only at t
  have id : (req p w z-w)+(1-p)*(w-z)=1-p := by rw [req_left]; ring
  have i := congrArg (fun s : ℝ => s*D) id
  dsimp only at i
  have l : (1-p)/M*D ≤ (1-p)*(W w x-W z x)+
       (W (req p w z) (x-p*(h*(1+z-w))) - line q A a (x-p*(h*(1+z-w)))) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ mp]
    linarith only [i,b,t]
  unfold line at u l
  unfold mix
  linarith only [u,l]

/-- A convenient way to check the forward inequality with an affine
support at the parent. Only the change of its height and slope enters. -/
theorem secant (l : line q B t x ≤ W y x)
    (v : (y-w)*D ≤ M*((B-A)+(x-q)*(t-a))) (mp : 0 < M) :
    (y-w)*D ≤ M*(W y x-line q A a x) := by
  apply v.trans
  apply mul_le_mul_of_nonneg_left _ mp.le
  unfold line at *
  linarith only [l]

structure Bound (k m j : ℕ) (h μ : ℝ) (W : ℝ → ℝ → ℝ) : Prop where
  scale : 0 < h
  free : 0 ≤ μ
  pos : ∀ y x, 0 ≤ y → y ≤ (m:ℝ)+2 → 0 ≤ W y x
  stop : ∀ y, 0 ≤ y → y ≤ (m:ℝ)+2 → h*y ≤ W y (h*y)
  check : ∀ w p x, 0 ≤ w → w ≤ (m:ℝ)+2 → 0 < p → p < 1 →
    req p w (feedback m w) ≤ (m:ℝ)+2 →
      ∃ q A a D, Test (k+1) (m+2) μ j h W w (feedback m w) p x q A a D

theorem Bound.tree (d : Bound k m j h μ W) (cap : ℝ) (hc : cap < 1) :
    Envelope (m+2) cap (feedback m) (price k m j h μ)
      (fun b y => W y (Support.pos h b y) / h) := by
  have hp := d.scale
  refine ⟨fun _ y l u => div_nonneg (d.pos y _ l u) hp.le,?_,?_,?_⟩
  · intro y l u
    rw [le_div_iff₀ hp,mul_comm]
    simpa only [Support.pos,Nat.cast_zero,sub_zero] using d.stop y l u
  · intro p hl hu
    have ph := sub_pos.mpr (hu.trans_lt hc)
    have mp := d.free
    unfold price factor pay odds
    positivity
  intro b p w _ pl _ ph wl wh _ _ y
  obtain ⟨q,A,a,D,test⟩ := d.check w p (Support.pos h b (feedback m w)) wl wh pl ph y
  have step := test.step (by positivity) (by positivity) ph
  have sel : Support.pos h (b+1) w =
      Support.pos h b (feedback m w) - h*(1+feedback m w-w) := by
    unfold Support.pos
    rw [Nat.cast_succ]
    ring
  have prior : Support.pos h (b+1) (req p w (feedback m w)) =
      Support.pos h b (feedback m w) - p*(h*(1+feedback m w-w)) := by
    unfold Support.pos
    rw [Nat.cast_succ,req_right]
    ring
  rw [sel,prior]
  unfold Support.price mix
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right step hp.le

theorem Bound.cost (d : Bound k m j h μ W) (C : Calibration k m) (deg : j ≤ m+1) :
    h * Prophet58.cost (m+2) C.t ≤ W (m+2) 0 +
      factor (k+1) (m+2) μ j * (val (k+1) (k+m+3) * moment k m j) := by
  have hp := d.scale
  have he := cost_le (d.tree C.p C.support.2) C.valid (by push_cast; exact le_rfl)
  have a : Support.pos h (m+2) (m+2) = 0 := by simp [Support.pos]
  rw [a,total_price,← add_div,le_div_iff₀ hp,mul_comm _ h] at he
  have u := d.free
  have y : 0 ≤ factor (k+1) (m+2) μ j := by unfold factor; positivity
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pay_bound C deg) y))

end
end Prophet58.Support.Sweep

