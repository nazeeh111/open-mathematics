import Std

namespace ReflectionParity

universe u
variable {α : Type u} [DecidableEq α]

/-- The fixed objects occurring in the finite enumeration. -/
def fixed (reflect : α → α) (objects : List α) : List α :=
  objects.filter (fun x => decide (reflect x = x))

/-- A finite set closed under an involution has the same parity as its fixed set. -/
theorem length_mod_two_eq_fixed (reflect : α → α)
    (involution : ∀ x, reflect (reflect x) = x) (objects : List α)
    (distinct : objects.Nodup)
    (closed : ∀ x ∈ objects, reflect x ∈ objects) :
    objects.length % 2 = (fixed reflect objects).length % 2 := by
  cases objects with
  | nil => rfl
  | cons x rest =>
    obtain ⟨xAbsent, restDistinct⟩ := List.nodup_cons.mp distinct
    by_cases xFixed : reflect x = x
    · have restClosed : ∀ y ∈ rest, reflect y ∈ rest := by
        intro y yMember
        rcases List.mem_cons.mp (closed y (List.mem_cons.mpr (Or.inr yMember))) with eq | member
        · have : y = x := by
            simpa [involution, xFixed] using congrArg reflect eq
          exact False.elim (xAbsent (this ▸ yMember))
        · exact member
      have ih := length_mod_two_eq_fixed reflect involution rest restDistinct restClosed
      simp [fixed, xFixed] at ih ⊢
      omega
    · have partnerMember : reflect x ∈ rest :=
        (List.mem_cons.mp (closed x (by simp))).resolve_left xFixed
      let remaining := rest.erase (reflect x)
      have remainingDistinct : remaining.Nodup := restDistinct.erase _
      have remainingClosed : ∀ y ∈ remaining, reflect y ∈ remaining := by
        intro y yMember
        have yRest := List.mem_of_mem_erase yMember
        have notPartner : y ≠ reflect x := by
          rintro rfl
          exact restDistinct.not_mem_erase yMember
        have imageNotX : reflect y ≠ x := by
          intro eq
          apply notPartner
          simpa [involution] using congrArg reflect eq
        have imageNotPartner : reflect y ≠ reflect x := by
          intro eq
          have : y = x := by simpa [involution] using congrArg reflect eq
          exact xAbsent (this ▸ yRest)
        have imageRest :=
          (List.mem_cons.mp (closed y (List.mem_cons.mpr (Or.inr yRest)))).resolve_left imageNotX
        exact (List.mem_erase_of_ne imageNotPartner).mpr imageRest
      have removePartner : rest.Perm (reflect x :: remaining) := List.perm_cons_erase partnerMember
      have shorter : remaining.length < (x :: rest).length := by
        have h := removePartner.length_eq
        simp at h ⊢
        omega
      have ih := length_mod_two_eq_fixed reflect involution remaining remainingDistinct remainingClosed
      have partnerNotFixed : reflect (reflect x) ≠ reflect x := by
        rw [involution]
        exact Ne.symm xFixed
      have fixedLength := (removePartner.filter (fun y => decide (reflect y = y))).length_eq
      have restLength := removePartner.length_eq
      simp [fixed, xFixed] at ⊢
      simp [partnerNotFixed] at fixedLength restLength
      unfold fixed at ih
      omega
termination_by objects.length

/-- The two directed lifts of each object in the enumeration. -/
def oriented (objects : List α) : List (α × Bool) :=
  objects.flatMap (fun x => [(x, false), (x, true)])

/-- Select the preferred direction among lifts that the action reverses.
The action lies over the object reflection and flips the two directions on
every fixed object. Thus selection returns one lift of each fixed object. -/
theorem selected_reversing_lifts
    (reflect : α → α) (act : α × Bool → α × Bool) (preferred : α → Bool)
    (liesOver : ∀ x b, (act (x, b)).1 = reflect x)
    (reverses : ∀ x b, reflect x = x → act (x, b) = (x, !b))
    (objects : List α) :
    ((oriented objects).filter (fun p =>
      decide (act p = (p.1, !p.2) ∧ p.2 = preferred p.1))) =
    (fixed reflect objects).map (fun x => (x, preferred x)) := by
  have reversing_iff (x : α) (b : Bool) : act (x, b) = (x, !b) ↔ reflect x = x := by
    constructor
    · intro eq
      rw [← liesOver x b, eq]
    · exact reverses x b
  induction objects with
  | nil => rfl
  | cons x rest ih =>
    change ([(x, false), (x, true)] ++ oriented rest).filter _ = _
    rw [List.filter_append, ih]
    by_cases h : reflect x = x <;> cases b : preferred x <;>
      simp [fixed, reversing_iff, h, b]

/-- Counting one preferred direction per reversing lift preserves the parity
of the unoriented enumeration. -/
theorem length_mod_two_eq_selected_reversing_lifts
    (reflect : α → α) (involution : ∀ x, reflect (reflect x) = x)
    (act : α × Bool → α × Bool) (preferred : α → Bool)
    (liesOver : ∀ x b, (act (x, b)).1 = reflect x)
    (reverses : ∀ x b, reflect x = x → act (x, b) = (x, !b))
    (objects : List α) (distinct : objects.Nodup)
    (closed : ∀ x ∈ objects, reflect x ∈ objects) :
    objects.length % 2 =
      ((oriented objects).filter (fun p =>
        decide (act p = (p.1, !p.2) ∧ p.2 = preferred p.1))).length % 2 := by
  rw [selected_reversing_lifts reflect act preferred liesOver reverses objects, List.length_map]
  exact length_mod_two_eq_fixed reflect involution objects distinct closed

end ReflectionParity
