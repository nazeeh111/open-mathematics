import Direct.RelayAnswers

/-! Mixed differences and their dependence on the exterior. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S : Finset I}
  {f : (I → Bool) → ℤ} {i : I}

def delta (i : I) (f : (I → Bool) → ℤ) (x : I → Bool) : ℤ :=
  f (Function.update x i true) - f (Function.update x i false)

/-- The indices are differentiated in the order listed. -/
def face : List I → ((I → Bool) → ℤ) → (I → Bool) → ℤ
  | [], g => g
  | j::l, g => face l (delta j g)

theorem split_face (l r : List I) (g : (I → Bool) → ℤ) :
    face (l ++ r) g = face r (face l g) := by
  induction l generalizing g with
  | nil => rfl
  | cons i t ih => exact ih (delta i g)

theorem delta_scope (e : depends f S) :
    depends (delta i f) (S.erase i) := by
  intro x y same
  have h (b : Bool) : f (Function.update x i b) = f (Function.update y i b) := by
    apply e
    intro j hj
    by_cases ne : j = i
    · subst j
      simp
    simp only [Function.update_of_ne ne,same j (mem_erase.mpr ⟨ne,hj⟩)]
  unfold delta
  rw [h true,h false]

theorem face_scope (l : List I) (e : depends f S) :
    depends (face l f) (S \ l.toFinset) := by
  induction l generalizing S f with
  | nil => simpa [face]
  | cons i l ih =>
    have eq : S \ (i::l).toFinset = (S.erase i) \ l.toFinset := by
      ext j
      simp only [mem_sdiff,List.toFinset_cons,mem_insert,mem_erase]
      tauto
    rw [eq,face]
    exact ih (delta_scope e)

theorem zero_face (l : List I) :
    face l (fun _ => (0:ℤ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [face,delta,sub_self] using ih

theorem absent (h : depends f S) (a : i ∉ S) :
    delta i f = fun _ => 0 := by
  funext x
  apply sub_eq_zero.mpr
  apply h
  intro j hj
  have ne : j ≠ i := by intro r; subst j;exact a hj
  simp [ne]

end Direct.Relay
