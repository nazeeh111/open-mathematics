import Prophet58.MarginCover
import Prophet58.MarginGuard
import Prophet58.ChannelComplete

/-! Locate any hypothetical failure of strict decrease in the finite
remainder and quantify the error it would force in both price records. -/
namespace Prophet58.Margin
noncomputable section
open Affine

def Failure (first second : List Strip) (k n : ℕ) : Prop :=
  Channel.remains k n ∧ ¬ Reach.outer k n ∧
    ∃ i j, k = i+1 ∧ n = i+j+2 ∧ ∃ b, Recorded first second (i+1) (j+2) b ∧
      b ≤ allowed (i+1) (j+2) ∧ Compared i j b ∧
      Nonempty (Calibration i j) ∧
      ∀ C : Calibration i j, b + size (i+1) (j+2)/400 +
        (i+1:ℝ)*(j+2:ℝ)*(IID.ratioInf k (n+1)/IID.ratioInf k n-1) < cost (j+2) C.t

theorem localize {first second : List Strip}
    (p : cover 5 (fun _ => 15) 6000 13 first = true)
    (q : cover 16 (fun t => 44*t-1) 3000 13 second = true)
    {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    IID.ratioInf k (n+1) < IID.ratioInf k n ∨ Failure first second k n := by
  by_cases e : IID.ratioInf k (n+1) < IID.ratioInf k n
  · exact .inl e
  have f : Channel.remains k n := by
    by_contra h
    exact e (IID.outside_finite hk ht h)
  have u : ¬ Reach.outer k n := by
    intro h
    exact e (sub_pos.mp (lt_trans (mul_pos (by norm_num : (0:ℝ) < 5/2) (requested_pos hk ht))
      (Reach.scaled hk ht h)))
  refine Or.inr ⟨f,u,?_⟩
  unfold Reach.outer at u
  have l : 5 ≤ k := by omega
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=i+j+2 := ⟨n-i-2,by omega⟩
  rw [show i+j+2+1-(i+1)=j+2 by omega,
      show i+j+2+1=i+1+(j+2) by omega] at u
  have m : 13 ≤ j+2 := by omega
  obtain ⟨b,entry,ub⟩ := certified p q l m (by omega) (by omega)
  push_cast at ub
  exact ⟨i,j,rfl,rfl,b,entry,ub,compared (by omega) (by omega) ub,
    calibration i j,fun C => necessary C (by omega) (by omega) ub (le_of_not_gt e)⟩

end
end Prophet58.Margin
