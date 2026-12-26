import Prophet58.ReachComplete
import Prophet58.MomentComplete

/-! An explicit accounting of any excess above a proposed cost bound.
The statement compares the two original infima, whether or not the
candidate is valid for the calibrated cost. -/
namespace Prophet58.Margin
noncomputable section
open Affine MeasureTheory

variable {i j k n : ℕ} {b : ℝ}

def balance (C : Calibration i j) (b : ℝ) :=
  size (i+1) (j+2)/400 - max 0 (cost (j+2) C.t - b)

def Compared (i j : ℕ) (b : ℝ) : Prop :=
  let r := IID.ratioInf (i+1) (i+j+3)
  ∀ C : Calibration i j,
    let z := balance C b
    (∀ L : Law, (j+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (i+1)) ∂IID.draws L (i+j+2))
        + mean L*z < (j+2:ℝ)*sSup (IID.rewards L (i+j+2) (i+1))) ∧
    r + min (z/((j+2:ℝ)*(i+j+2:ℝ))) (z/(j+2:ℝ)) < IID.ratioInf (i+1) (i+j+2)

theorem strict_balance (C : Calibration i j) (hk : 4 ≤ i+1) (hm : 4 ≤ j+2)
    (hb : b ≤ allowed (i+1) (j+2)) :
    balance C b < deficit C.t - cost (j+2) C.t := by
  have test := Moment.verified_bound hk hm C
  unfold balance
  unfold allowed at hb
  linarith only [hb,test,le_max_right (0:ℝ) (cost (j+2) C.t-b)]

theorem compared (hk : 4 ≤ i+1) (hm : 4 ≤ j+2) (hb : b ≤ allowed (i+1) (j+2)) :
    Compared i j b := by
  unfold Compared
  rw [IID.original (by omega : i+1 ≤ i+j+3),IID.original (by omega : i+1 ≤ i+j+2)]
  dsimp only
  intro C
  have h := strict_balance C hk hm hb
  constructor
  · intro L
    rw [IID.original_prophet L (by omega),(IID.optimal L (i+j+2) (i+1)).csSup_eq]
    have p : 0 < mean L := L.positive
    exact lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left h p)) (C.reward L)
  · refine lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (lt_min ?_ ?_)) C.comparison
    · exact lt_of_le_of_lt (min_le_left _ _) (div_lt_div_of_pos_right h (by positivity))
    · exact lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_right h (by positivity))

def Strict (k n : ℕ) : Prop :=
  1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
    IID.ratioInf k n-IID.ratioInf k (n+1)

theorem excess (hk : 4 ≤ i+1) (hm : 4 ≤ j+2)
    (hb : b ≤ allowed (i+1) (j+2)) (hf : ¬ Strict (i+1) (i+j+2)) :
    ∀ C : Calibration i j, b < cost (j+2) C.t := by
  intro C
  by_contra e
  have h := le_of_not_gt e
  have v := strict_balance C hk hm hb
  rw [balance,max_eq_left (sub_nonpos.mpr h),sub_zero] at v
  apply hf
  apply Affine.scale_gap
  apply Affine.original (by omega) (by omega)
  rw [show i+j+2+1-(i+1)=j+2 by omega]
  exact Affine.transfer C v

end
end Prophet58.Margin
