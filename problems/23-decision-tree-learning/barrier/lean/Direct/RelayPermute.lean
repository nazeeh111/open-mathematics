import Direct.RelayFaces

/-! Order independence and cancellation of an absent coordinate. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S : Finset I}
  {f : (I → Bool) → ℤ} {l r : List I}

theorem commuting (i j : I) (g : (I → Bool) → ℤ) :
    delta i (delta j g) = delta j (delta i g) := by
  by_cases e : i = j
  · rw [e]
  funext x
  unfold delta
  simp only [Function.update_comm e]
  omega

theorem permute (p : List.Perm l r) (g : (I → Bool) → ℤ) :
    face l g = face r g := by
  induction p generalizing g with
  | nil => rfl
  | cons i _ ih => exact ih (delta i g)
  | swap i j l => simp only [face,commuting i j]
  | trans _ _ ih ik => exact (ih g).trans (ik g)

theorem skipped (h : depends f S) (m : ¬ l.toFinset ⊆ S) :
    face l f = fun _ => 0 := by
  induction l generalizing S f with
  | nil => simp at m
  | cons i l ih =>
    rw [face]
    by_cases a : i ∈ S
    · apply ih (S := S.erase i) (delta_scope h)
      intro b
      exact m (by rw [List.toFinset_cons];exact insert_subset a (b.trans (erase_subset _ _)))
    rw [absent h a,zero_face]

theorem fixed_zero (h : ∀ x y, f x = f y) (m : r ≠ []) :
    face r f = fun _ => 0 := by
  cases r with
  | nil => exact (m rfl).elim
  | cons i l =>
    have h0 : delta i f = fun _ => 0 := by
      funext x
      exact sub_eq_zero.mpr (h _ _)
    rw [face,h0,zero_face]

end Direct.Relay
