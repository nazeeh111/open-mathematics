import Direct.PilotFront
import Direct.RelayFull

/-! Variation only on the face and a last-coordinate identity. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot Direct.Relay

variable {I : Type} [DecidableEq I] {l : List I} {S : Finset I}
   {x : I → Bool} {f g : (I → Bool) → ℤ}

/-- Constancy outside the varied coordinates is imposed only on the cube
through the stated word. -/
theorem face_congr (h : ∀ y, (∀ j, j ∉ l → x j = y j) → f y = g y) :
    face l f x = face l g x := by
  induction l generalizing f g with
  | nil => exact h x (fun _ _ => rfl)
  | cons i t ih =>
    rw [face,face]
    apply ih
    intro y p
    have a (b : Bool) : f (Function.update y i b) = g (Function.update y i b) := by
      apply h
      intro j n
      have e : j ≠ i := fun r => n (List.mem_cons.mpr (Or.inl r))
      rw [Function.update_of_ne e]
      exact p j (fun r => n (List.mem_cons.mpr (Or.inr r)))
    rw [delta,delta,a true,a false]

theorem face_last {i : I} (m : i ∈ S) :
    face S.toList f = delta i (face (S.erase i).toList f) := by
  have e : S \ S.erase i = {i} := by
    ext j
    by_cases q : j = i
    · subst j
      simp [m]
    simp [q]
  rw [factor_face (erase_subset i S),e]
  simp [face]

theorem nonzero_branch {i : I} (m : i ∈ S) (hit : face S.toList f x ≠ 0) :
    ∃ b : Bool, face (S.erase i).toList f (Function.update x i b) ≠ 0 := by
  by_contra! h
  rw [face_last m,delta,h true,h false,sub_zero] at hit
  exact hit rfl

def label (t : Test I) (y : I → Bool) : ℤ := (t.run y).toNat

theorem branch_value {i : I} {guess : Bool} {u : Bool → Test I}
    (free : i ∉ S) :
    face S.toList (label (.ask i guess u)) x =
    face S.toList (label (u (x i))) x := by
  apply face_congr
  intro y eq
  have same := eq i (by simpa using free)
  rw [label,label,Test.run,← same]

end Direct.Twin
