import Comparison.Frame

/-! A finite time partition can be built by adding one point on
the left. Its length and the number of passes are independent. -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6200

variable {m k n : ℕ} {B D t r : ℝ} {W H U fee : ℝ → ℝ}

def cover (m : ℕ) (fee : ℝ → ℝ) (B t : ℝ) (W : ℝ → ℝ) :=
  ∃ (n : ℕ) (T : ℕ → ℝ) (V F : ℕ → ℝ → ℝ),
    T n = t ∧ V n = W ∧ (∀ y ∈ Icc (0:ℝ) 1, F 0 y ≤ 0) ∧
    (∀ i, Frame m fee B (T i) (V i) (F i)) ∧
    (∀ i, T (i+1) ≤ T i) ∧
    ∀ i, ∀ y ∈ Icc (0:ℝ) 1,
      (T i-T (i+1))*F (i+1) y ≤ V i y-V (i+1) y

theorem finish (m : ℕ) (low : 0 ≤ B) (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p) :
    cover m fee B 1 (fun _ => B) :=
  ⟨0,fun _ => 1,fun _ _ => B,fun _ _ => 0,rfl,rfl,fun _ _ => le_rfl,
    fun _ => Frame.stop _ low free,fun _ => le_rfl,fun _ _ _ => by simp⟩

def extend {α : Type} (n : ℕ) (f : ℕ → α) (x : α) (i : ℕ) : α :=
  if i ≤ n then f i else x

theorem cover.prepend (e : cover m fee B t W)
    (a : Frame m fee B r U H) (rt : r ≤ t)
    (time : ∀ y ∈ Icc (0:ℝ) 1, (t-r)*H y ≤ W y-U y) :
    cover m fee B r U := by
  obtain ⟨n,T,V,F,hT,hV,h₀,hf,ht,hs⟩ := e
  refine ⟨n+1,extend n T r,extend n V U,extend n F H,?_,?_,?_,?_,?_,?_⟩
  · simp [extend]
  · simp [extend]
  · simpa [extend] using h₀
  · intro i
    by_cases l : i ≤ n
    · simpa [extend,l] using hf i
    · simpa [extend,l] using a
  · intro i
    rcases lt_trichotomy i n with l|l|l
    · simpa [extend,l.le,show i+1 ≤ n by omega] using ht i
    · subst i
      simpa [extend,hT] using rt
    · simp [extend,not_le.mpr l,show ¬i+1 ≤ n by omega]
  intro i y hy
  rcases lt_trichotomy i n with l|l|l
  · simpa [extend,l.le,show i+1 ≤ n by omega] using hs i y hy
  · subst i
    simpa [extend,hT,hV] using time y hy
  · simp [extend,not_le.mpr l,show ¬i+1 ≤ n by omega]

theorem cover.translate (e : cover m fee B t W) {a b : ℝ} (l : 0 ≤ a) (h : B+a ≤ b) :
    cover m fee b t (fun y => W y+a) := by
  obtain ⟨n,T,V,F,hT,hV,h₀,hf,ht,hs⟩ := e
  refine ⟨n,T,fun i y => V i y + a,F,hT,?_,h₀,fun i => (hf i).raise l h,ht,?_⟩
  · simp only [hV]
  intro i y hy
  dsimp only
  linarith only [hs i y hy]

theorem split_witness {p x y z : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hl : x ≤ y) (f : y < mix p x z) :
    ∃ q ∈ Icc (0:ℝ) 1, p*(y-x) = q*((1-p)*(z-y)) := by
  have g := mul_nonneg hp.1.le (sub_nonneg.mpr hl)
  have h : p*(y-x) < (1-p)*(z-y) := by unfold mix at f;linarith only [f]
  have d := g.trans_lt h
  exact ⟨_,⟨div_nonneg g d.le,(div_le_one d).mpr h.le⟩,
    (div_mul_cancel₀ _ d.ne').symm⟩

theorem cover.realize (e : cover m fee B t W)
    (first : ((m:ℝ)+2)*t = 1) (low : 0 ≤ D)
    (line : ∀ y ∈ Icc (0:ℝ) 1, W y = D*y)
    (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p ≤ (1-p)*D+fee p) :
    ∃ (c : Clock) (n : ℕ) (T : ℕ → ℝ) (V F : ℕ → ℝ → ℝ),
      Start c n m fee T V F B D := by
  obtain ⟨n,T,V,F,hT,hV,h₀,hf,ht,hs⟩ := e
  let c : Clock := ⟨m+2,by positivity,fun i => T i-T (i+1),
    fun i => sub_nonneg.mpr (ht i)⟩
  refine ⟨c,n,T,V,F,?_,fun i => le_rfl,free,?_,low,price,fun i => (hf i).base,
    fun i => (hf i).bound,fun i => (hf i).pos,h₀,fun y hy i => hs i y hy,
    fun p hp x hx z hz i => (hf i).shape p hp x hx z hz,?_⟩
  · rw [hT]
    exact first
  · rw [hV]
    exact line
  intro p hp x y z l a r u h
  obtain ⟨q,hq,eq⟩ := split_witness hp a h
  exact ⟨q,hq,fun i => (hf i).test p hp x y z l a r u h q hq eq⟩

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem cover.comparison (e : cover m fee B t W)
    (first : ((m:ℝ)+2)*t = 1) (low : 0 ≤ D)
    (line : ∀ y ∈ Icc (0:ℝ) 1, W y = D*y)
    (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p ≤ (1-p)*D+fee p)
    (C : Calibration k m) {saving : ℝ}
    (h : B + sumFee fee C.t ≤ deficit C.t-saving) (s : 0 ≤ saving) :
    saving / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  obtain ⟨_,_,_,_,_,f⟩ := e.realize first low line free price
  exact f.comparison ν ν' C h s

#print axioms cover.comparison
#print axioms cover.prepend
end
end Prophet58.Encounter.Wait
