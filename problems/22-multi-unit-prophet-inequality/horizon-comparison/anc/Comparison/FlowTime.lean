import Comparison.Rising
import Comparison.GeometricTime

/-! Average a whole profile before using its local inequalities. After
the reduction to increasing mean, a smaller expected time can only
make the local test harder. -/
namespace Prophet58.Encounter.Wait
noncomputable section
open Set MeasureTheory IID
set_option maxHeartbeats 4600000
set_option maxRecDepth 6800

variable {m k b n : ℕ} {fee : ℝ → ℝ} {x y z d p B : ℝ}
  {W H : ℕ → ℝ → ℝ} {T : ℕ → ℝ} {c : Clock}

def offset (m : ℕ) (p x y z d : ℝ) :=
  (1-p)*(1+passMass m d)*(z-y)-p*takeMass m d*(y-x)

theorem shift (m b : ℕ) (p x y z d : ℝ) :
    localCost m b p x y z d =
      offset m p x y z d - ((b:ℝ)+1)*(mix p x z-y) := by
  unfold localCost offset mix
  ring

def row (c : Clock) (m : ℕ) (p x y z d cost t : ℝ) (W H : ℝ → ℝ) :=
  p*W x+(1-p)*W z+offset m p x y z d ≤
    W y+(1-p)/c.M*H z+((mix p x z-y)*c.M)*t+cost

def steps (c : Clock) (W : ℕ → ℝ → ℝ) (n b : ℕ) (y : ℝ) :=
  c.avg b (fun i => W i y) n

theorem combine {cost : ℝ} (i : ℕ) (h : ∀ j, row c m p x y z d cost (T j) (W j) (H j)) :
    p*steps c W n i x+(1-p)*steps c W n i z+offset m p x y z d ≤
      steps c W n i y+(1-p)/c.M*steps c H n i z+
        ((mix p x z-y)*c.M)*c.avg i T n+cost := by
  unfold row at h
  have v := c.mono i h n
  simp only [steps,Clock.plus,Clock.const,Clock.scale] at v ⊢
  exact v

structure Plan (c : Clock) (n m : ℕ) (fee : ℝ → ℝ) (T : ℕ → ℝ)
    (W H : ℕ → ℝ → ℝ) (B : ℝ) : Prop where
  origin : T n = 0
  time : ∀ i, T i - T (i+1) ≤ c.h i
  free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p
  base : ∀ i, 0 ≤ W i 0
  start : 0 ≤ W n 1
  max : ∀ i, ∀ y ∈ Icc (0:ℝ) 1, W i y ≤ B
  pos : ∀ i, ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ H i y
  endcost : ∀ y ∈ Icc (0:ℝ) 1, H 0 y ≤ 0
  advance : ∀ y ∈ Icc (0:ℝ) 1, ∀ i, c.h i*H (i+1) y ≤ W i y-W (i+1) y
  shape : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
    ∀ i, mix p (W i x) (W i z) ≤ W i (mix p x z)
  local_bound : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x y z : ℝ,
    0 ≤ x → x ≤ y → y < z → z ≤ 1 → y < mix p x z →
    ∃ d ∈ Icc (0:ℝ) 1, ∀ i, row c m p x y z d (fee p) (T i) (W i) (H i)

theorem Plan.reserve (e : Plan c n m fee T W H B) (b : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    steps c H n (b+1) z ≤ c.M*(steps c W n (b+1) z-steps c W n b z) :=
  c.advance (g:=fun i => H i z) (f:=fun i => W i z) (e.endcost z hz) (e.advance z hz) b n

theorem Plan.ready (e : Plan c n m fee T W H B) : Rising m fee (steps c W n) := by
  refine ⟨?_,e.start,e.free,?_,?_,?_⟩
  · intro b
    have g := c.mono b e.base n
    rw [Clock.const] at g
    exact g
  · intro b _ z hz
    have g := c.mono (b+1) (fun i => e.pos i z hz) n
    rw [Clock.const] at g
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((show 0 ≤ steps c H n (b+1) z from g).trans
      (e.reserve b hz)) c.pos)
  · intro b _ p hp x hx z hz
    have s := c.mono (b+1) (e.shape p hp x hx z hz) n
    unfold steps mix
    unfold mix at s
    simp only [Clock.plus,Clock.scale] at s
    exact s
  intro b _ p hp x y z l a r u f
  obtain ⟨d,hd,s⟩ := e.local_bound p hp x y z l a r u f
  refine ⟨d,hd,?_⟩
  have delay := c.time T e.time (b+1) n
  rw [e.origin,sub_zero,Nat.cast_succ] at delay
  have add := mul_le_mul_of_nonneg_left delay (sub_nonneg.mpr f.le)
  have pos := sub_nonneg.mpr hp.2.le
  have due := mul_le_mul_of_nonneg_left (e.reserve b ⟨l.trans (a.trans r.le),u⟩)
    (div_nonneg pos c.pos.le)
  rw [← mul_assoc,div_mul_cancel₀ _ c.pos.ne'] at due
  have total := combine (n:=n) (b+1) s
  rw [shift]
  change _ + (p*_+(1-p)*_) ≤ _
  linarith only [due,total,add]

theorem Plan.ceiling (e : Plan c n m fee T W H B)
    (b : ℕ) (hx : x ∈ Icc (0:ℝ) 1) : steps c W n b x ≤ B := by
  have v := c.mono b (fun i => e.max i x hx) n
  rw [Clock.const] at v
  exact v

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Plan.comparison (e : Plan c n m fee T W H B) (C : Calibration k m)
    {saving : ℝ} (h : B + sumFee fee C.t ≤ deficit C.t-saving) (s : 0 ≤ saving) :
    saving / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) :=
  e.ready.comparison ν ν' C (fun _ hx => (add_le_add (e.ceiling (m+2) hx) (le_refl _)).trans h) s

#print axioms Plan.ready
#print axioms Plan.comparison
end
end Prophet58.Encounter.Wait
