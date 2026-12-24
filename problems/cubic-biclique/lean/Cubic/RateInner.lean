import Cubic.RateSignal

/-! Pairing the centred same-side joint kernel with A². -/
noncomputable section
namespace Cubic.Rate
open Finset

variable {S I : Type*} [Fintype S] [Fintype I]
  {W : Matrix S S ℝ} {μ : S → ℝ}

theorem av_cross (m f g : S → ℝ) :
    av m f * av m g = av m (fun i => av m (fun j => f i * g j)) := by
  simp only [av_mul,av_right]

theorem av_comm₂ (m : I → ℝ) (p : S → ℝ) (f : I → S → S → ℝ) :
    av m (fun i => av p (fun y => av p (f i y))) =
      av p (fun y => av p (fun z => av m (fun i => f i y z))) := by
  rw [av_comm]
  exact av_congr _ fun y => av_comm m p (fun i => f i y)

private theorem weighted_entry (h : Normal W μ) (x : S) :
    av (law μ) (fun p => common W μ p * signal W μ x p ^ 2) =
    av μ (fun y => av μ (fun z => centered W x y * centered W x z * cov W μ y z)) := by
  calc
    _ = av (law μ) (fun p => av μ (fun y => av μ (fun z =>
          centered W x y * centered W x z *
            (common W μ p * (deviation W μ p y * deviation W μ p z))))) := by
      refine av_congr _ fun p => ?_
      rw [signal,pow_two,av_cross,← av_mul]
      refine av_congr _ fun y => ?_
      rw [← av_mul]
      exact av_congr _ fun z => by ring
    _ = _ := by
      rw [av_comm₂]
      simp only [av_mul,centered_joint h]

theorem test_lower (h : Normal W μ) :
    fourth W μ / 5 ≤ av μ (fun y => av μ (fun z => test W μ y z * cov W μ y z)) := by
  have hl := weighted_signal h
  simp only [weighted_entry h] at hl
  rw [av_comm₂] at hl
  apply hl.trans_eq
  refine av_congr _ fun y => av_congr _ fun z => ?_
  rw [av_right,test_av]
  congr 1
  exact av_congr _ fun x => by rw [sym h x y,sym h x z]

theorem fourth_le_cov (h : Normal W μ) :
    fourth W μ ≤ 25 * av μ (fun x => av μ (fun y => cov W μ x y ^ 2)) := by
  have h0 : 0 ≤ av μ (fun i => av μ (fun j =>
      test W μ i j ^ 2 - 10 * (test W μ i j * cov W μ i j) + 25 * cov W μ i j ^ 2)) :=
    av_nn h.mass fun i => av_nn h.mass fun j => by
      linarith only [sq_nonneg (test W μ i j - 5 * cov W μ i j)]
  simp only [av_add,av_sub,av_mul] at h0
  have hl := test_lower h
  unfold fourth at hl ⊢
  linarith only [h0,hl]

end Cubic.Rate
