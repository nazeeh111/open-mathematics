import Direct.ExplainContinue

/-! Amortizing consecutive differences at one mask. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K]
  {p : Finset I → Finset J → K} {S X : Finset I} {Z : Finset J}
  {a : Depth I} {j k : ℕ}

theorem no_loss (a : Depth I) (p : Finset I → Finset J → K)
    (Z : Finset J) (k : ℕ) (S X : Finset I) :
    retain a p Z (remain p) k S X ≤ remain p S := by
  induction k generalizing S X with
  | zero => exact le_rfl
  | succ k ih =>
    rw [retain,← mean_const (I := I) (remain p S)]
    apply mean_mono
    intro Y
    split_ifs with e
    · exact (mean_const _).le
    let v := pick a p S Z X Y e
    exact (ih (insert v.i S) v.x).trans ((Move_dec v).trans (sub_le_self _ (by norm_num)))

theorem cost_small (j : ℕ) : (j : ℚ) + 1 ≤ 2^(j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ _ (j+1),Nat.cast_succ]
    have : 0 ≤ (j:ℚ) := by positivity
    linarith only [this,ih]

/-- Starting at a retained point with nonzero value, aim to take
j more steps. Even choices based on all the previous evaluations
satisfy this bound. -/
theorem reuse (a : Depth I) (ne : diff p S Z X ≠ 0) (enough : j ≤ k) :
    retain a p Z (remain p) k S X ≤
      remain p S - j + (j:ℚ) * 2^j * mass p S Z := by
  induction j generalizing k S X with
  | zero => simpa using no_loss a p Z k S X
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      let B := remain p S - (j+1:ℚ) + (j:ℚ) * 2^(j+1) * mass p S Z
      let P := fun Y => diff p S Z Y ≠ 0
      have nonneg : 0 ≤ mass p S Z := prob_pos _
      have step : retain a p Z (remain p) (k+1) S X ≤
          mean (fun Y => B + ((j:ℚ)+1)*ind (P Y)) := by
        rw [retain]
        apply mean_mono
        intro Y
        split_ifs with e
        · have hy : P Y := fun h => ne (e.trans h)
          rw [ind,if_pos hy]
          have : 0 ≤ (j:ℚ) * 2^(j+1) * mass p S Z := by positivity
          unfold B
          linarith only [this]
        let v := pick a p S Z X Y e
        apply le_trans (ih v.hit (Nat.succ_le_succ_iff.mp enough))
        have mul := mul_le_mul_of_nonneg_left
          (change_mass (p := p) v.fresh Z) (show 0 ≤ (j:ℚ) * 2^j by positivity)
        have extra : 0 ≤ ((j:ℚ)+1)*ind (P Y) := by
          unfold ind
          split <;> positivity
        unfold B
        rw [pow_succ]
        linarith only [mul,Move_dec v,extra]
      apply step.trans
      rw [mean_add,mean_const,mean_scale]
      change B + ((j:ℚ)+1)*mass p S Z ≤ _
      rw [Nat.cast_succ]
      unfold B
      linarith only [mul_le_mul_of_nonneg_right (cost_small j) nonneg]

end Walk

end Direct.Explain
