import Prophet58.AffineJump

/-! A program consists of upper samples and tests at those samples.
It controls every real state and every true budget up to L. -/
namespace Prophet58.Affine
noncomputable section
open Set

def fee (B : ℝ → ℝ) (p : ℝ) := (1-p)*B p

structure Program (L : ℕ) (D : ℕ → Samples) (a cap : ℝ) (B : ℝ → ℝ) : Prop where
  pos : 0 < a
  order : a ≤ cap
  last : cap < 1
  free : B a = 0
  nn : ∀ p, 0 < p → p ≤ cap → 0 ≤ B p
  initial : ∀ ⦃x c⦄, (D 0).atMost x c → x ≤ c
  previous : ∀ b, b < L → baseline (D (b+1)) (D b)
  step : ∀ b, b < L → ∀ p, a ≤ p → p ≤ cap → legal L (D (b+1)) (D b) p (B p)

variable {L M m : ℕ} {D E : Samples} {a cap p C : ℝ} {B : ℝ → ℝ}

theorem legal_of_le (h : legal L D E p C) (hM : M ≤ L) : legal M D E p C := by
  intro x c hx hy
  obtain ⟨G,ok,step⟩ := h hx hy
  refine ⟨G,fun d hd => ?_,step⟩
  have t := pow_le_pow_of_le_one hd.1 hd.2 hM
  linarith only [t,ok d hd]

theorem less (h : baseline D E) (j : legal M D E a 0)
    (ha : 0 < a) (h₁ : a < 1) (hp : p ≤ a) {w z d : ℝ}
    (jump : 0 ≤ 1+z-w) (hd : d ∈ Icc (0:ℝ) 1) (ew : z=d*w-d^M) :
    mix p (value D w) (value E z) ≤ value D (req p w z) := by
  have r := propagate h j ha h₁ le_rfl jump hd ew
  rw [req_left,mul_zero,add_zero] at r
  rw [req_left]
  exact free_interval (convex D) _ _ _ h₁ hp r

namespace Program
variable {D : ℕ → Samples} (h : Program L D a cap B)
include h

theorem start (x : ℝ) : x ≤ value (D 0) x := by
  let l : Line (D 0) := ⟨1,0,zero_le_one,le_rfl,le_rfl,
    fun {_ _} u => by simpa using h.initial u⟩
  simpa [l,Line.eval] using l.below x

theorem payment (p : ℝ) (hp : 0 < p) (hu : p ≤ cap) : 0 ≤ fee B p :=
  mul_nonneg (sub_nonneg.mpr (hu.trans h.last.le)) (h.nn p hp hu)

theorem envelope (hL : m+2 ≤ L) :
    Envelope (m+2:ℝ) cap (feedback m) (fee B) (fun b => value (D b)) := by
  refine ⟨fun b y _ _ => positive (D b) y,fun y _ _ => h.start y,h.payment,?_⟩
  intro b p w hb hp hu h1 hw hv _ _ _
  have small : b+1 ≤ m+2 := by exact_mod_cast hb
  have bl : b < L := small.trans hL
  obtain ⟨g,d,hd,ew⟩ := parametrization m hw hv
  rcases le_total a p with low|high
  · have legal := legal_of_le (h.step b bl p low hu) hL
    exact propagate (h.previous b bl) legal hp h1 (h.nn p hp hu) g hd ew
  · have legal := legal_of_le (h.step b bl a le_rfl h.order) hL
    rw [h.free] at legal
    exact le_add_of_le_of_nonneg
      (less (h.previous b bl) legal h.pos (h.order.trans_lt h.last) high g hd ew)
      (h.payment p hp hu)

theorem increase {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    value (D i) i ≤ value (D j) j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have u := shift (D := D (j+1)) (E := D j)
      (fun {_ _} s => h.previous j hj s) (j+1:ℝ)
    rw [add_sub_cancel_right] at u
    rw [Nat.cast_succ]
    exact (ih (Nat.le_of_succ_le hj)).trans u

theorem bound (hL : m+2 ≤ L) {t : Tree}
    (v : Valid (m+2) cap (feedback m) (m+2) (m+2) t)
    {c : ℝ} (s : (D L).atMost L c) :
    cost (m+2) t ≤ c + sumFee (fee B) t := by
  have u := h.increase hL le_rfl
  push_cast at u
  have f := cost_le (h.envelope hL) v (by push_cast;exact le_rfl)
  exact f.trans (add_le_add (u.trans (sample s)) le_rfl)

end Program
end
end Prophet58.Affine
