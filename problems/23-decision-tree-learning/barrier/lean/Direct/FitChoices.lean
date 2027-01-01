import Direct.FitSettings

/-!
# Width, phases, and list lengths as integers

The degree of freedom in choosing the phase width is retained until
the last step. The displayed algorithm uses the ceiling of d/k.
-/

namespace Direct.Fit

def scales (L t : ℕ) := L + t + 9
def envelope (L u : ℕ) := 2*(L+u+12)
def batch (d k : ℕ) := (d-1)/k + 1
def phases (d k : ℕ) := k / batch d k + 1
def choices (h t b : ℕ) := 256 * h^2 * 2^(b+t)

def bound (n L u t : ℕ) : ℕ :=
  let d := envelope L u
  let k := scales L t
  phaseCap n d k (phases d k) (choices (L+u+12) t (batch d k))

theorem plan_dimensions {s L t u : ℕ} (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L)
    (tu : t ≤ u) :
    let d := envelope L u
    let k := scales L t
    Dimensions (plan s L u t) d k (batch d k) (phases d k)
      (choices (L+u+12) t (batch d k)) := by
  let d := envelope L u
  let k := scales L t
  let b := batch d k
  have hs' : 0 < (s:ℚ) := Nat.cast_pos.mpr hs
  have hh : 0 < ((L+u+12:ℕ):ℚ) := by positivity
  have kk : 0 < k := by unfold k scales; omega
  have bb : 0 < b := Nat.succ_pos _
  have cover : k ≤ b * phases d k := by
    have lt : k < (k/b+1)*b :=
      (Nat.div_lt_iff_lt_mul bb).mp (Nat.lt_succ_self _)
    rw [Nat.mul_comm]
    exact lt.le

  refine ⟨?_, ?_, kk, ?_, cover, Nat.succ_pos _, ?_⟩
  · simp only [plan,scales]
    rw [pow_add (2:ℚ) (L+t) 9, pow_add (2:ℚ) L t]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : (0:ℚ) ≤ 2^t)]
  · have le : u+5+1 ≤ 3*envelope L u := by unfold envelope; omega
    have step := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) le
    have one : (1:ℚ) ≤ 2^(u+5) := one_le_pow₀ (by norm_num)
    simp only [plan]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [pow_succ] at step
    rw [add_mul,one_mul,one_div,inv_mul_cancel₀ (by positivity)]
    linarith only [step,one]
  · unfold scales envelope
    omega
  · change 2 * ((L+u+12:ℕ):ℚ) * 2^b ≤
      (choices (L+u+12) t b : ℚ) * ((1 / (2:ℚ)^t / (32*((L+u+12:ℕ):ℚ))) / 4)
    rw [choices, Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_ofNat, pow_add]
    apply le_of_eq
    field_simp
    ring

end Direct.Fit
