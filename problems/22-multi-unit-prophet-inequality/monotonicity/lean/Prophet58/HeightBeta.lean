import Prophet58.Sharp
import Mathlib.Tactic.LinearCombination

/-! A cap relative to the mean. The retained share is determined by a
single capped binomial count. -/
namespace Prophet58.Height
noncomputable section
open Set Threshold

def share (n k : ℕ) (B : ℝ) :=
  B * Beta.capped (1/B) n k / n

variable {B q : ℝ}

/-- A lost success belongs to a subset of k+1 successes. -/
theorem overflow (hq : 0 ≤ q) (hu : q ≤ 1) (n k : ℕ) :
    (n:ℝ)*q - Beta.capped q n k ≤ (n.choose (k+1):ℝ) * q^(k+1) := by
  induction n generalizing k with
  | zero => simp [Beta.capped]
  | succ n ih =>
    cases k with
    | zero => simp [Beta.capped]
    | succ k =>
      have x := mul_le_mul_of_nonneg_left (ih k) hq
      have y := mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hu)
      have z : 0 ≤ q * ((n.choose (k+1+1):ℝ) * q^(k+1+1)) := by positivity
      rw [Beta.capped,Nat.choose_succ_succ]
      simp only [Nat.cast_add,Nat.cast_one]
      linear_combination x + y + z

theorem positive (hb : 1 ≤ B) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    0 < share n k B := by
  have h : 0 < B := zero_lt_one.trans_le hb
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      have a := (show 0 < 1/B by positivity).trans_le
        (cap_ge (by positivity : 0 ≤ 1/B) ((div_le_iff₀ h).mpr (by simpa using hb)) n k)
      exact div_pos (mul_pos h a) (by positivity)

theorem at_most_one (hb : 1 ≤ B) {k n : ℕ} (hn : 0 < n) :
    share n k B ≤ 1 := by
  have h := zero_lt_one.trans_le hb
  have t : 1/B ≤ 1 := (div_le_iff₀ h).mpr (by simpa using hb)
  rw [share,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cap_range (by positivity : 0 ≤ 1/B) t n k).2 h.le).trans ?_
  field_simp

theorem share_error (hb : 1 ≤ B) (k n : ℕ) (hn : 0 < n) :
    1 - share n k B ≤ (n.choose (k+1):ℝ) / ((n:ℝ) * B^k) := by
  have h := zero_lt_one.trans_le hb
  have t : 1/B ≤ 1 := (div_le_iff₀ h).mpr (by simpa using hb)
  have z := overflow (by positivity : 0 ≤ 1/B) t n k
  have m : (0:ℝ) < n := by positivity
  have e := mul_le_mul_of_nonneg_left z (show 0 ≤ B/(n:ℝ) by positivity)
  calc
    1 - share n k B = B/(n:ℝ)*((n:ℝ)*(1/B)-Beta.capped (1/B) n k) := by
      unfold share
      field_simp
      ring
    _ ≤ _ := e
    _ = _ := by rw [pow_succ]; field_simp; ring

def ramp (B q : ℝ) := min (B*q) 1

theorem ramp_cont (B : ℝ) : Continuous (ramp B) := by unfold ramp; fun_prop

theorem ramp_supply (hb : 1 ≤ B) (k m : ℕ) :
    supply k m (ramp B) = share (k+m+2) (k+1) B * ((k:ℝ)+m+2) := by
  have h := zero_lt_one.trans_le hb
  have hq : 1/B ∈ unit := ⟨by positivity,(div_le_iff₀ h).mpr (by simpa using hb)⟩
  have w : ramp B = B • (fun p : ℝ => min p (1/B)) := by
    funext p
    rw [Pi.smul_apply,smul_eq_mul,mul_min_of_nonneg _ _ h.le,mul_one_div,
      div_self h.ne']
    rfl
  rw [w,supply_mul,capped_mass k m hq,share]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]

end
end Prophet58.Height
