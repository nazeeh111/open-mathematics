import Prophet58.Score

/-! A call is the upper envelope over all quantile cutoffs. These
identities do not assume a differentiable or strictly concave reward. -/
namespace Prophet58.Crossing
noncomputable section
open Set Threshold Score
set_option maxHeartbeats 2000000

def call (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Threshold.next f 0 x - x

def gap (f : ℝ → ℝ) (t x y : ℝ) :=
  mix t (call f x) (call f y) - call f (mix t x y)

def dilate (f : ℝ → ℝ) (r p : ℝ) : ℝ :=
  r * f (min (p/r) 1)

def diff (f : ℝ → ℝ) (i j : ℕ) :=
  gain f i (j+1) - gain f i j

variable {f : ℝ → ℝ} {r p t : ℝ} {i j : ℕ}

theorem call_ge (hf : Continuous f) (hp : p ∈ unit) (x : ℝ) :
    f p - p*x ≤ call f x := by
  have a := at_most hf 0 x hp
  unfold call
  unfold mix at a
  linarith only [a]

theorem call_eq (hf : Continuous f) (x : ℝ) :
    ∃ p ∈ unit, call f x = f p - p*x := by
  obtain ⟨p,hp,e,_⟩ := attains hf 0 x
  exact ⟨p,hp,by rw [call,e]; unfold reward mix; ring⟩

theorem gain_eq (hf : Continuous f) (i j : ℕ) :
    gain f i (j+1) = call f (price f i j) := by
  apply le_antisymm
  · obtain ⟨p,hp,e,_⟩ := attains hf (dp f i j) (dp f i (j+1))
    have b := call_ge hf hp (price f i j)
    rw [gain,dp,e]
    unfold price at b ⊢
    unfold reward mix
    linarith only [b]
  · obtain ⟨p,hp,e⟩ := call_eq hf (price f i j)
    have b := lower hf i j hp
    rw [e]
    unfold gain price
    unfold mix at b
    linarith only [b]

theorem gap_nonneg (hf : Continuous f) (ht : t ∈ unit) (x y : ℝ) :
    0 ≤ gap f t x y := by
  obtain ⟨p,hp,e⟩ := call_eq hf (mix t x y)
  have b := mix_mono ht.1 ht.2 (call_ge hf hp x) (call_ge hf hp y)
  rw [gap,e]
  unfold mix at b ⊢
  linarith only [b]

theorem continuous_dilate (hf : Continuous f) (r : ℝ) :
    Continuous (dilate f r) := by
  unfold dilate
  exact continuous_const.mul (hf.comp ((continuous_id'.div_const _).min continuous_const))

theorem price_nonneg (hf : Good f) (i j : ℕ) :
    0 ≤ price f i j :=
  sub_nonneg.mpr (slot_mono hf.cont endpt hf.pos i j)

theorem dilate_pay (hf : Continuous f) (hp : p ∈ unit) (hr : 0 < r)
    {x : ℝ} (hx : 0 ≤ x) :
    dilate f r p - p*x ≤ r * call f x := by
  have hq : min (p/r) 1 ∈ unit :=
    ⟨le_min (div_nonneg hp.1 hr.le) zero_le_one,min_le_right _ _⟩
  have a := mul_le_mul_of_nonneg_left (call_ge hf hq x) hr.le
  have c : r * min (p/r) 1 ≤ p := by
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp (min_le_left _ _)
  unfold dilate
  linarith only [a,mul_le_mul_of_nonneg_right c hx]

theorem change (f : ℝ → ℝ) (i j : ℕ) :
    price f (i+1) j = price f i j + diff f i j := by
  unfold price diff gain
  ring

theorem diff_nonneg (hf : Good f) (i j : ℕ) : 0 ≤ diff f i j := by
  have a := hf.rising i j
  rw [change] at a
  linarith only [a]

end
end Prophet58.Crossing
