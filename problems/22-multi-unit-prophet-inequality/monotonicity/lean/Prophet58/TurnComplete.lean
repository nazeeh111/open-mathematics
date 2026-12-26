import Prophet58.TurnEvent
import Prophet58.TurnTilt
import Prophet58.PairComplete

/-! Any deletion from a long word law with the prescribed long event
probability misses the short one by a definite amount. -/
namespace Prophet58.Turn
noncomputable section
open Rank

theorem obstruction (L : Calibration 1 38) (S : Calibration 1 37)
    {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (w : Fin n → Bits)
    (r : Fin n → ℕ) (hr : ∀ i, r i < 40)
    (h : ∑ i, p i * waits 40 (w i) = avg L.t (waits 40)) :
    avg S.t (waits 39) + 1/50000 <
      ∑ i, p i * waits 39 (Rank.erase (r i) 40 (w i)) := by
  have e := monotone p hp w r hr
  rw [h,← late_avg L.fit] at e
  rw [← late_avg S.fit]
  refine lt_of_lt_of_le ?_ e
  linarith only [above L,below S]

def Realizes (L : Calibration 1 38) (S : Calibration 1 37) :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → Bits) (r : Fin n → ℕ),
    (∀ i, 0 ≤ p i) ∧ (∀ i, r i < 40) ∧
    (∑ i, p i * waits 40 (w i)) = avg L.t (waits 40) ∧
    (∑ i, p i * waits 39 (Rank.erase (r i) 40 (w i))) = avg S.t (waits 39)

theorem comparison :
    IID.ratioInf 2 42 < IID.ratioInf 2 41 ∧
    Nonempty (Calibration 1 38) ∧ Nonempty (Calibration 1 37) ∧
    ∀ L S, ¬ Realizes L S := by
  refine ⟨IID.two_decreasing (T:=41) (by decide),calibration _ _,calibration _ _,?_⟩
  rintro L S ⟨n,p,w,r,hp,hr,h,e⟩
  have a := obstruction L S p hp w r hr h
  rw [e] at a
  linarith only [a]

end
end Prophet58.Turn
