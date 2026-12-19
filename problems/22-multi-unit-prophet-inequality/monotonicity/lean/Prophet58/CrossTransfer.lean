import Prophet58.CrossInterp
import Prophet58.CrossCalibrate
import Prophet58.CrossEnergy

/-! The interpolation identity and both inequalities use a calibrated
neighbor. The neighbor policy may be selected once, before any trial
reward is tested. The backward comparison retains its variance bound. -/
namespace Prophet58.Crossing
noncomputable section
open Threshold Score Set
set_option maxHeartbeats 2500000

def localCost (w : ℕ → ℕ → ℝ) : Test :=
  fun i j _ => w i j

def up (f : ℝ → ℝ) (h : ℝ) := dilate f (1-h)
def down (f : ℝ → ℝ) (h : ℝ) := dilate f (1+h)

def nonnegativeSteps (w : ℕ → ℕ → ℝ) (N : ℕ) :=
  ∀ i < N, ∀ j, 0 ≤ w i j

theorem regular_local (w : ℕ → ℕ → ℝ) : Regular (localCost w) :=
  fun _ _ => continuous_const

variable {k n N i j : ℕ} {r s h p : ℝ} {f : ℝ → ℝ} {R : Sum}

theorem forward_pair (hf : Good f) (v : Visits N k R)
    (hN : 1 < (N:ℝ)) (he : h = (N:ℝ)⁻¹) :
    nonnegativeSteps (forward f h) N ∧
    R (localCost (forward f h)) ≤ R (defect (lengthen f h) (up f h)) := by
  subst h
  have h0 := zero_lt_one.trans hN
  have hi := inv_pos.mpr h0
  have h1 := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)
  refine ⟨fun i h j => forward_nonneg hf hi.le h1 (frac h.le h0) j,?_⟩
  apply v.mono (regular_local _) (regular_defect _ (continuous_dilate hf.cont _))
  intro i hi j _ p hp
  exact forward_le hf hp h1 (frac hi.le h0) j

theorem backward_pair (hf : Good f) (v : Visits n k R)
    (hn : 0 < (n:ℝ)) (he : h = (n:ℝ)⁻¹) :
    R (localCost (backward f h)) ≤ R (defect (shorten f h) (down f h)) ∧
    R (energy f h) ≤ f 1^2 + 2*f 1*R (unpaid f h) := by
  subst h
  have hi := inv_pos.mpr hn
  refine ⟨?_,energy_le hf v hi.le (mul_inv_cancel₀ hn.ne')⟩
  apply v.mono (regular_local _) (regular_defect _ (continuous_dilate hf.cont _))
  intro i h j _ p hp
  exact backward_le hf hp (add_pos zero_lt_one hi) (frac h.le hn) j

theorem backward_formula (hh : 0 ≤ h) (hp : p ∈ unit) (f : ℝ → ℝ) (i j : ℕ) :
    defect (shorten f h) (down f h) i j p =
    unpaid f h i j p + (i+1:ℝ)*h*slack f h (i+1) j p -
      (1-i*h)*h*(p/(1+h))*diff f i j := by
  rw [defect,shorten_line,down,dilate,min_eq_left (small_rate hh hp).1.2,
    unpaid,slack,slack,change]
  unfold mix
  have c : 0 < 1+h := by linarith
  field_simp
  ring

theorem forward_identity (o : Optimal k n r f) (v : Calibrated k (n+1) s R)
    (he : h = ((n+1:ℕ):ℝ)⁻¹) :
    R (defect (lengthen f h) (up f h)) =
    residual k n (n+1) r s f (up f h) := by
  refine defect_eq o v ?_ ?_ ?_ (continuous_dilate o.base.cont _)
  · intro i
    simp [lengthen,slot_zero,mix]
  · intro j
    simp [lengthen,time_zero,mix]
  · rw [he,lengthen_start f _ _ (by positivity),Nat.add_sub_cancel]

theorem backward_identity (o : Optimal k (n+1) r f) (v : Calibrated k n s R)
    (hn : 0 < (n:ℝ)) (he : h = (n:ℝ)⁻¹) :
    R (defect (shorten f h) (down f h)) =
    residual k (n+1) n r s f (down f h) := by
  refine defect_eq o v ?_ ?_ ?_ (continuous_dilate o.base.cont _)
  · intro i
    simp [shorten,slot_zero,mix]
  · intro j
    simp [shorten,time_zero,mix]
  · rw [he,shorten_start f _ _ hn]

end
end Prophet58.Crossing
