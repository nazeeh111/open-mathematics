import Prophet58.StripValue
import Prophet58.StripJump

/-! Interior inequality including the cases where the rejection
successor lies in the preceding time strip or beyond the spatial grid. -/
namespace Prophet58.Strip
noncomputable section
open Pair

variable {a b : Slice} {t j i m k : ℕ} {N p g x s w : ℝ}

theorem recovered_size (h : atNode a j i ≤ atNode b j i) :
    stepSize (atNode b j i-atNode a j i) = sample b j i - sample a j i := by
  rw [stepSize,Nat.cast_sub h,sub_div]
  rfl

def Admits (s x g : ℝ) (j : ℕ) := ∀ t i : ℕ, (t:ℝ) ≤ s → (↑(i-1:ℕ):ℝ) ≤ x →
    ∀ v : Jump, v.allowed (clock t j i) = true → g ≤ length v.g

theorem local_prices (h : verified t a b) (hj : 1 ≤ j) (hu : j ≤ 3)
    (hn : 216 ≤ N) (hp : 0 ≤ p) (hb : p ≤ 1) (hg : 0 ≤ g) (hl : g ≤ 24)
    (r : Admits s x g j) (ht : (t:ℝ) ≤ s) (hi : (↑(i-1:ℕ):ℝ) ≤ x) :
    p*form (sample a (j-1)) (sample a j) i g ≤
      (1-p)*(216/N)*(sample b j i-sample a j i)+payment N p ∧
    p*form (sample b (j-1)) (sample b j) i g ≤
      (1-p)*(216/N)*(sample b j i-sample a j i)+payment N p := by
  obtain ⟨v,hv⟩ := h.tests hj hu (min_le_right i width)
  have hx : (↑(min i width-1:ℕ):ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.sub_le_sub_right (min_le_left i width) 1)).trans hi
  have e := r _ _ ht hx v hv.step
  have u := hv.step
  rw [Jump.allowed,decide_eq_true_eq] at u
  have cv := h.conv (show j-1 ≤ 3 by omega)
  rw [cap_step a b j i,← recovered_size hv.inc]
  exact ⟨(mul_le_mul_of_nonneg_left (cap_form a hj i hl) hp).trans
    (vertex u.1 hg e hn hp hb hv.fee cv.1 hv.dom),
    (mul_le_mul_of_nonneg_left (cap_form b hj i hl) hp).trans
    (vertex u.1 hg e hn hp hb hv.fee' cv.2 hv.dom')⟩

variable (P : Model)

theorem Model.node (hj : 1 ≤ j) (hu : j ≤ 3)
    (hn : 216 ≤ N) (hp : 0 ≤ p) (hb : p ≤ 1) (hg : 0 ≤ g) (hl : g ≤ 24)
    (hs : 216/N ≤ s) (ht : s < 216)
    (r : Admits s x g j) (hi : (↑(i-1:ℕ):ℝ) ≤ x) :
    p*form (P.atTime (j-1) s) (P.atTime j s) i g ≤
      (1-p)*(P.atTime j s i - P.atTime j (s-216/N) i)+payment N p := by
  have n : 0 < N := by linarith only [hn]
  rw [Model.atTime,Model.atTime,form_time]
  apply temporal (u := fun t => P.row j t i) (by positivity) ((div_le_one n).mpr hn) hs
  intro t h
  have hu' : t < B := by
    have e := h.trans_lt ht
    unfold B
    exact_mod_cast e
  exact local_prices (P.steps _ hu') hj hu hn hp hb hg hl r h hi

theorem Model.interior (hj : 1 ≤ j) (hu : j ≤ 3)
    (hn : 216 ≤ N) (hp : 0 ≤ p) (hb : p ≤ 1) (hg : 0 ≤ g) (hl : g ≤ 24)
    (hs : 216/N ≤ s) (ht : s < 216) (hy : 0 ≤ x-p*g)
    (r : Admits s x g j) :
    mix p (P.value (j-1) s (x+(24-g))) (P.value j (s-216/N) x) ≤
      P.value j s (x-p*g)+payment N p := by
  have n : 0 < N := by linarith only [hn]
  have a : 0 ≤ s := (show 0 ≤ 216/N by positivity).trans hs
  exact spatial (P.shape (by omega) a ht) (P.shape hu a ht) hp hb hg hl
    (by linarith only [hy,mul_nonneg hp hg]) hy
    (fun _ hi => P.node hj hu hn hp hb hg hl hs ht r hi)

def tick (m b : ℕ) := (b:ℝ)*(216/((m:ℝ)+5))
def position (j b : ℕ) (y : ℝ) := 24*(y-b+3-j)

theorem jump_le (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    24*(1+feedback m w-w) ≤ 24 := by
  obtain ⟨d,hd,e,a⟩ := Pair.chart _ hw hu
  rw [a,e]
  have q := pow_le_pow_of_le_one hd.1 hd.2 (show m+1 ≤ m+2 by omega)
  linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (m:ℝ)+1 by positivity),
    pow_nonneg hd.1 (m+1)]

theorem admissible (hw : 0 ≤ w) (hb : w ≤ (m:ℝ)+2)
    (hn : 216 ≤ (m:ℝ)+5) (hu : j ≤ 3) :
    Admits (tick m (k+1)) (position j k (feedback m w)) (24*(1+feedback m w-w)) j := by
  intro t i ht hi v hv
  apply gate hv hw hb hn hu ht
  rw [Nat.cast_succ]
  unfold position at hi
  linarith only [hi]

end
end Prophet58.Strip
