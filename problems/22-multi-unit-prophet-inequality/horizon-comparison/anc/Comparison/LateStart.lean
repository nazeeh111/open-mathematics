import Comparison.FlowTime

/-! The first pass is treated exactly. From then on the averaging
clock starts one step from zero. This permits a price for the first
time interval independent of a large upper bound for the pass budget. -/
namespace Prophet58.Encounter.Wait
noncomputable section
open Set MeasureTheory IID
set_option maxHeartbeats 4800000
set_option maxRecDepth 6200

variable {k m b n : ℕ} {fee : ℝ → ℝ} {x y z d p B D : ℝ}
  {W H : ℕ → ℝ → ℝ} {T : ℕ → ℝ} {c : Clock}

def actual (c : Clock) (W : ℕ → ℝ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | b+1 => steps c W n b

structure Start (c : Clock) (n m : ℕ) (fee : ℝ → ℝ) (T : ℕ → ℝ)
    (W H : ℕ → ℝ → ℝ) (B D : ℝ) : Prop where
  origin : c.M*T n = 1
  time : ∀ i, T i - T (i+1) ≤ c.h i
  free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p
  line : ∀ y ∈ Icc (0:ℝ) 1, W n y = D*y
  low : 0 ≤ D
  price : ∀ p ∈ Ioo (0:ℝ) 1, p ≤ (1-p)*D+fee p
  base : ∀ i, 0 ≤ W i 0
  max : ∀ i, ∀ y ∈ Icc (0:ℝ) 1, W i y ≤ B
  pos : ∀ i, ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ H i y
  endcost : ∀ y ∈ Icc (0:ℝ) 1, H 0 y ≤ 0
  advance : ∀ y ∈ Icc (0:ℝ) 1, ∀ i, c.h i*H (i+1) y ≤ W i y-W (i+1) y
  shape : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
    ∀ i, mix p (W i x) (W i z) ≤ W i (mix p x z)
  local_bound : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x y z : ℝ,
    0 ≤ x → x ≤ y → y < z → z ≤ 1 → y < mix p x z →
    ∃ d ∈ Icc (0:ℝ) 1, ∀ i, row c m p x y z d (fee p) (T i) (W i) (H i)

theorem Start.reserve (e : Start c n m fee T W H B D) (b : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    steps c H n (b+1) z ≤ c.M*(steps c W n (b+1) z-steps c W n b z) :=
  c.advance (g:=fun i => H i z) (f:=fun i => W i z) (e.endcost z hz) (e.advance z hz) b n

theorem Start.step0 (e : Start c n m fee T W H B D)
    (hp : p ∈ Ioo (0:ℝ) 1) (l : 0 ≤ x) (a : x ≤ y) (r : y < z) (u : z ≤ 1) :
    localCost m 0 p x y z 0 + mix p (W n x) 0 ≤ W n y + fee p := by
  have yu := r.le.trans u
  rw [e.line x ⟨l,a.trans yu⟩,e.line y ⟨l.trans a,yu⟩]
  simp only [localCost,mix,takeMass,passMass,Nat.cast_zero,zero_pow (by omega : m+1 ≠ 0),
    zero_pow (by omega : m+2 ≠ 0),mul_zero,zero_sub,sub_zero,add_zero,zero_add,mul_one,zero_mul]
  have p₁ := mul_le_mul_of_nonneg_right (e.price p hp) (l.trans a)
  linarith only [p₁,mul_le_of_le_one_right (e.free _ hp) yu,mul_nonneg hp.1.le l,
     mul_le_mul_of_nonneg_left a (mul_nonneg hp.1.le e.low)]

theorem Start.ready (e : Start c n m fee T W H B D) : Rising m fee (actual c W n) := by
  refine ⟨?_,le_rfl,e.free,?_,?_,?_⟩
  · intro b
    cases b with
    | zero => exact le_rfl
    | succ b =>
      have g := c.mono b e.base n
      rw [Clock.const] at g
      exact g
  · intro b _ z hz
    cases b with
    | zero =>
      change 0 ≤ W n z
      rw [e.line _ hz]
      exact mul_nonneg e.low hz.1
    | succ b =>
      have g := c.mono (b+1) (fun i => e.pos i z hz) n
      rw [Clock.const] at g
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((show 0 ≤ steps c H n (b+1) z from g).trans
        (e.reserve b hz)) c.pos)
  · intro b _ p hp x hx z hz
    have s := c.mono b (e.shape p hp x hx z hz) n
    simp only [actual,steps,mix,Clock.plus,Clock.scale] at s ⊢
    exact s
  intro b _ p hp x y z l a r u f
  cases b with
  | zero => exact ⟨0,⟨le_rfl,zero_le_one⟩,e.step0 hp l a r u⟩
  | succ b =>
    obtain ⟨d,hd,s⟩ := e.local_bound p hp x y z l a r u f
    refine ⟨d,hd,?_⟩
    have delay : c.M*c.avg (b+1) T n ≤ ((b+1:ℕ):ℝ)+1 := by
      linarith only [e.origin,c.time T e.time (b+1) n]
    have add := mul_le_mul_of_nonneg_left delay (sub_nonneg.mpr f.le)
    have pos := sub_nonneg.mpr hp.2.le
    have due := mul_le_mul_of_nonneg_left (e.reserve b ⟨l.trans (a.trans r.le),u⟩)
      (div_nonneg pos c.pos.le)
    rw [← mul_assoc,div_mul_cancel₀ _ c.pos.ne'] at due
    have total := combine (n:=n) (b+1) s
    rw [shift,actual,actual]
    change _ + (p*_+(1-p)*_) ≤ _
    linarith only [due,total,add]

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Start.comparison (e : Start c n m fee T W H B D) (C : Calibration k m)
    {saving : ℝ} (h : B + sumFee fee C.t ≤ deficit C.t-saving) (s : 0 ≤ saving) :
    saving / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  apply e.ready.comparison ν ν' C _ s
  intro x hx
  have v := c.mono (m+1) (fun i => e.max i x hx) n
  rw [Clock.const] at v
  exact (add_le_add v (le_refl _)).trans h

#print axioms Start.comparison
end
end Prophet58.Encounter.Wait
