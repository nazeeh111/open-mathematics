import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The binary tree is the virtual history of the policy at the longer horizon.
The record at an interior visit contains its selection probability, the two
posterior deletion masses w and z and both possible continuations. Real
visit masses for the shorter policy are multiplied by M throughout.
-/

namespace Prophet58
noncomputable section

def mix (p x y : ℝ) : ℝ := p * x + (1-p) * y

theorem mix_mono {p x y u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : x ≤ u) (hy : y ≤ v) : mix p x y ≤ mix p u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx hp)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'))

theorem mix_add (p x y u v : ℝ) :
    mix p (x+u) (y+v) = mix p x y + mix p u v := by
  unfold mix
  ring

def req (p w z : ℝ) : ℝ := mix p w z + (1-p)

theorem req_left (p w z : ℝ) :
    req p w z = w + (1-p) * (1+z-w) := by unfold req mix; ring

theorem req_right (p w z : ℝ) :
    req p w z = z + 1 - p * (1+z-w) := by unfold req mix; ring

inductive Tree where
  | full (unused : ℝ)
  | forced (slots deficit : ℝ)
  | step (p w z : ℝ) (take pass : Tree)

/-- A local transition uses the feedback equation, or clears the
outstanding deletion. At equality either presentation of a zero split works. -/
inductive Valid (M cap : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → Tree → Prop where
  | full {b y l} (hy : 0 ≤ y) (hy' : y ≤ M) (hl : 0 ≤ l) :
       Valid M cap f b y (.full l)
  | forced {y j c} (hy : 0 ≤ y) (hy' : y ≤ M) (hc : 0 ≤ c) (hc' : c ≤ j) :
       Valid M cap f 0 y (.forced j c)
  | step {b y p w s r} (hy : 0 ≤ y) (hy' : y ≤ M)
       (hp : 0 < p) (hp' : p ≤ cap) (hp1 : p < 1) (hz : f w ≤ M-1)
       (rule : y = req p w (f w) ∨ (y ≤ 1-p ∧ w = 0 ∧ f w = 0))
       (left : Valid M cap f (b+1) w s) (right : Valid M cap f b (f w) r) :
       Valid M cap f (b+1) y (.step p w (f w) s r)

variable {M cap y p w z : ℝ} {f : ℝ → ℝ} {b : ℕ} {t : Tree}

theorem Valid.range (h : Valid M cap f b y t) : 0 ≤ y ∧ y ≤ M := by
  cases h with
  | full l u _ | forced l u _ _ | step l u => exact ⟨l,u⟩

theorem req_pos (hp : 0 ≤ p) (hp1 : p < 1) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 < req p w z :=
  add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hp hw) (mul_nonneg (sub_nonneg.mpr hp1.le) hz))
    (sub_pos.mpr hp1)

/-- The lower and upper constraints on y are precisely the admissible
skip probabilities. The posterior given a virtual rejection is z / M. -/
theorem skip_feasible (hy : 0 ≤ y) (hp1 : p ≤ 1)
    (hr : y = req p w z ∨ (y ≤ 1-p ∧ w = 0 ∧ z = 0)) :
    0 ≤ y - mix p w z ∧ y - mix p w z ≤ 1-p := by
  rcases hr with rfl | ⟨h,rfl,rfl⟩
  · unfold req
    constructor <;> linarith
  · simpa [mix] using And.intro hy h

theorem rows (M p w z y : ℝ) :
    (p*w+(1-p)*z+(y-mix p w z) = y) ∧
    (p*(M-w)+(1-p)*(M-1-z)+(req p w z-y) = M-y) ∧
    (p*w+p*(M-w) = p*M) ∧
    ((1-p)*z+(1-p)*(M-1-z)+(req p w z-y)+(y-mix p w z) = (1-p)*M) := by
  unfold req mix
  exact ⟨by ring, by ring, by ring, by ring⟩

def layer (q s r : ℝ) := min s (q*(s+r))

def split (M q p w z : ℝ) :=
  layer q (p*w) ((1-p)*z) +
  layer q (p*(M-w)) ((1-p)*(M-1-z))

def actual (M q y p w z : ℝ) :=
  layer q (p*w) ((1-p)*z) +
  layer q (p*(M-w)) ((1-p)*(M-1-z)+(req p w z-y))

theorem layer_le {q : ℝ} (hq : 0 ≤ q) (hy : y ≤ req p w z) :
    split M q p w z ≤ actual M q y p w z := by
  unfold split actual layer
  apply add_le_add le_rfl
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ hq
  linarith only [hy]

def deficit : Tree → ℝ
  | .full _ => 0
  | .forced _ c => c
  | .step p _ _ s r => mix p (deficit s) (deficit r)

def cost (y : ℝ) : Tree → ℝ
  | .full _ => 0
  | .forced .. => y
  | .step p w z s r => mix p (cost w s) (cost z r)

def target (M q : ℝ) : Tree → ℝ
  | .full _ => 0
  | .forced j c => q*(M*j-c)
  | .step p w z s r => split M q p w z + mix p (target M q s) (target M q r)

def shorter (M q y : ℝ) : Tree → ℝ
  | .full _ => 0
  | .forced j _ => q*(M*j-y)
  | .step p w z s r => actual M q y p w z + mix p (shorter M q w s) (shorter M q z r)

theorem coverage (h : Valid M cap f b y t) {q : ℝ} (hq : 0 ≤ q) :
    target M q t + q*(deficit t - cost y t) ≤ shorter M q y t := by
  induction h with
  | full => simp [target,deficit,cost,shorter]
  | forced => simp only [target,deficit,cost,shorter]; exact le_of_eq (by ring)
  | @step b y p w s r hy _ hp _ hp1 _ rule _ _ ih1 ih2 =>
    have hu : y ≤ req p w (f w) := by
      have hv := (skip_feasible hy hp1.le rule).2
      unfold req
      linarith
    have h1 := layer_le (M := M) hq hu
    have h2 := mix_mono hp.le hp1.le ih1 ih2
    simp only [target,deficit,cost,shorter]
    unfold mix at h2 ⊢
    linarith only [h1,h2]

theorem zero_cost (h : Valid M cap f b y t) (h0 : y = 0) : cost y t = 0 := by
  induction h with
  | full => rfl
  | forced => exact h0
  | @step b y p w s r hy _ hp _ hp1 _ rule h1 h2 ih1 ih2 =>
    have hz : w=0 ∧ f w=0 := by
      rcases rule with eq | hclip
      · have hpos := req_pos hp.le hp1 h1.range.1 h2.range.1
        linarith
      · exact hclip.2
    simp [cost, ih1 hz.1, ih2 hz.2, mix]

def sumFee (fee : ℝ → ℝ) : Tree → ℝ
  | .full _ | .forced .. => 0
  | .step p _ _ s r => fee p + mix p (sumFee fee s) (sumFee fee r)

theorem sum_nonneg {g : ℝ → ℝ} (h : Valid M cap f b y t)
    (hg : ∀ p, 0 < p → p ≤ cap → 0 ≤ g p) : 0 ≤ sumFee g t := by
  induction h with
  | full | forced => exact le_rfl
  | step _ _ hp hc hp1 _ _ _ _ hs hr =>
    exact add_nonneg (hg _ hp hc)
      (add_nonneg (mul_nonneg hp.le hs) (mul_nonneg (sub_nonneg.mpr hp1.le) hr))

/-- A local envelope only needs to control unclipped transitions. -/
structure Envelope (M cap : ℝ) (f g : ℝ → ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  nonnegative : ∀ b y, 0 ≤ y → y ≤ M → 0 ≤ U b y
  terminal : ∀ y, 0 ≤ y → y ≤ M → y ≤ U 0 y
  fee : ∀ p, 0 < p → p ≤ cap → 0 ≤ g p
  step : ∀ (b : ℕ) p w, (b+1:ℝ) ≤ M → 0 < p → p ≤ cap → p < 1 → 0 ≤ w → w ≤ M →
    0 ≤ f w → f w ≤ M-1 → req p w (f w) ≤ M →
    mix p (U (b+1) w) (U b (f w)) ≤ U (b+1) (req p w (f w)) + g p

theorem cost_le {U : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (e : Envelope M cap f g U) (h : Valid M cap f b y t) (hb : (b:ℝ) ≤ M) :
    cost y t ≤ U b y + sumFee g t := by
  induction h with
  | full l u _ => exact le_add_of_le_of_nonneg (e.nonnegative _ _ l u) le_rfl
  | forced l u _ _ => exact le_add_of_le_of_nonneg (e.terminal _ l u) le_rfl
  | @step b y p w s r hy hy' hp hc hp1 hz rule h1 h2 ih1 ih2 =>
    have hb' : (b+1:ℝ) ≤ M := by simpa only [Nat.cast_succ] using hb
    specialize ih1 hb
    specialize ih2 (by linarith only [hb'])
    rcases rule with hr | hclip
    · have he := e.step b p w hb' hp hc hp1 h1.range.1 h1.range.2 h2.range.1 hz
        (hr ▸ hy')
      have hi := mix_mono hp.le hp1.le ih1 ih2
      rw [mix_add] at hi
      simp only [cost,sumFee,hr]
      exact hi.trans (by linarith)
    · have hn := sum_nonneg (Valid.step hy hy' hp hc hp1 hz (Or.inr hclip) h1 h2) e.fee
      have hn' := e.nonnegative (b+1) y hy hy'
      have hs := zero_cost h1 hclip.2.1
      have hr := zero_cost h2 hclip.2.2
      rw [cost, hs, hr, show mix p 0 0 = 0 from by simp [mix]]
      exact add_nonneg hn' hn

/-- Combine the layer transfer with a local potential on an arbitrary finite tree. -/
theorem layer_gain {U : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (e : Envelope M cap f g U) (h : Valid M cap f b y t) (hb : (b:ℝ) ≤ M) :
    target M q t + q*(deficit t - U b y - sumFee g t) ≤ shorter M q y t := by
  apply le_trans _ (coverage h hq)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [cost_le e h hb]) hq)

end
end Prophet58
