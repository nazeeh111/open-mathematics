import Prophet58.CrossCall

/-! Affine interpolation in remaining time. The parameter h is the
reciprocal of the horizon at which the test is applied. The two
directions have different linear terms but retain the full Jensen gap. -/
namespace Prophet58.Crossing
noncomputable section
open Set Threshold Score
set_option maxHeartbeats 2400000

def lengthen (f : ℝ → ℝ) (h : ℝ) : Table :=
  fun i j => mix (i*h) (dp f (i-1) j) (dp f i j)

def shorten (f : ℝ → ℝ) (h : ℝ) : Table :=
  fun i j => mix (i*h) (dp f (i+1) j) (dp f i j)

def forward (f : ℝ → ℝ) (h : ℝ) (i j : ℕ) :=
  i*h*h*(gain f (i-1) (j+1) - gain f i (j+1)) +
  (1-h)*gap f (i*h) (price f (i-1) j) (price f i j)

def backward (f : ℝ → ℝ) (h : ℝ) (i j : ℕ) :=
  -(1-i*h)*h*(gain f i (j+1) - gain f (i+1) (j+1)) +
  (1+h)*gap f (i*h) (price f (i+1) j) (price f i j)

variable {f : ℝ → ℝ} {h p : ℝ} {i j : ℕ}

theorem lengthen_line (f : ℝ → ℝ) (h p : ℝ) (i j : ℕ) :
    line (lengthen f h) i j p =
    (i*h)*gain f (i-1) (j+1) + (1-(i+1:ℝ)*h)*gain f i (j+1) +
    p*mix (i*h) (price f (i-1) j) (price f i j) := by
  cases i with
  | zero =>
    simp only [line,lengthen,gain,price,mix,Nat.cast_zero,Nat.cast_succ, Nat.zero_sub,
      Nat.add_sub_cancel]
    ring
  | succ i =>
    simp only [line,lengthen,gain,price,mix,Nat.cast_succ,Nat.add_sub_cancel]
    ring

theorem shorten_line (f : ℝ → ℝ) (h p : ℝ) (i j : ℕ) :
    line (shorten f h) i j p =
    (1-i*h)*gain f i (j+1) + ((i+1:ℝ)*h)*gain f (i+1) (j+1) +
    p*mix (i*h) (price f (i+1) j) (price f i j) := by
  simp only [line,shorten,gain,price,mix,Nat.cast_succ]
  ring

theorem mix_price (hf : Good f) (ht : i*h ∈ unit) (u v j : ℕ) :
    0 ≤ mix (i*h) (price f u j) (price f v j) :=
  add_nonneg (mul_nonneg ht.1 (price_nonneg hf _ _))
    (mul_nonneg (sub_nonneg.mpr ht.2) (price_nonneg hf _ _))

theorem forward_le (hf : Good f) (hp : p ∈ unit)
    (hr : 0 < 1-h) (ht : i*h ∈ unit) (j : ℕ) :
    forward f h i j ≤ line (lengthen f h) i j p - dilate f (1-h) p := by
  have e := dilate_pay hf.cont hp hr (mix_price hf ht (i-1) i j)
  rw [forward,lengthen_line,gap,← gain_eq hf.cont,← gain_eq hf.cont]
  unfold mix at e ⊢
  linarith only [e]

theorem backward_le (hf : Good f) (hp : p ∈ unit)
    (hr : 0 < 1+h) (ht : i*h ∈ unit) (j : ℕ) :
    backward f h i j ≤ line (shorten f h) i j p - dilate f (1+h) p := by
  have e := dilate_pay hf.cont hp hr (mix_price hf ht (i+1) i j)
  rw [backward,shorten_line,gap,← gain_eq hf.cont,← gain_eq hf.cont]
  unfold mix at e ⊢
  linarith only [e]

theorem forward_nonneg (hf : Good f) (hh : 0 ≤ h) (hr : 0 < 1-h)
    (ht : i*h ∈ unit) (j : ℕ) : 0 ≤ forward f h i j := by
  have b : gain f i (j+1) ≤ gain f (i-1) (j+1) := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact hf.falling i j
  exact add_nonneg (mul_nonneg (mul_nonneg ht.1 hh) (sub_nonneg.mpr b))
    (mul_nonneg hr.le (gap_nonneg hf.cont ht _ _))

theorem frac {i N : ℕ} (hi : i ≤ N) (hN : 0 < (N:ℝ)) :
    i*(N:ℝ)⁻¹ ∈ unit := by
  rw [← div_eq_mul_inv]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le,
    (div_le_iff₀ hN).mpr (by rw [one_mul]; exact_mod_cast hi)⟩

theorem lengthen_start (f : ℝ → ℝ) (N k : ℕ) (hN : 0 < (N:ℝ)) :
    lengthen f (N:ℝ)⁻¹ N k = dp f (N-1) k := by
  simp only [lengthen,mul_inv_cancel₀ hN.ne',mix,one_mul,sub_self,zero_mul,add_zero]

theorem shorten_start (f : ℝ → ℝ) (N k : ℕ) (hN : 0 < (N:ℝ)) :
    shorten f (N:ℝ)⁻¹ N k = dp f (N+1) k := by
  simp only [shorten,mul_inv_cancel₀ hN.ne',mix,one_mul,sub_self,zero_mul,add_zero]

end
end Prophet58.Crossing
