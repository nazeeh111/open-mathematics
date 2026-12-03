import Mathlib.Data.Fintype.Card
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Hom.Basic

namespace IrvingLeather.ForcedCut

variable {J : Type*} [PartialOrder J]

/-- The finite-poset ideal lattice also includes the empty downset. -/
def Ideals (J : Type*) [PartialOrder J] := {s : Set J // ∀ ⦃x y⦄, y ∈ s → x ≤ y → x ∈ s}

instance : PartialOrder (Ideals J) := inferInstanceAs (PartialOrder (Subtype _))

def closure (marks : Set J) : Ideals J :=
  ⟨{x | ∃ m ∈ marks, x ≤ m}, by
    rintro x y ⟨m,hm,hy⟩ h
    exact ⟨m,hm,h.trans hy⟩⟩

theorem forces (marks : Set J) (I : Ideals J) :
    closure marks ≤ I ↔ marks ⊆ I.val := by
  constructor
  · intro h m hm
    exact h (show m ∈ (closure marks).val from ⟨m,hm,le_rfl⟩)
  · rintro h x ⟨m,hm,le⟩
    exact I.property (h hm) le

abbrev Rest (A : Ideals J) := {x : J // x ∉ A.val}
abbrev Above (A : Ideals J) := {I : Ideals J // A ≤ I}

def restrict (A : Ideals J) (I : Above A) : Ideals (Rest A) :=
  ⟨{x | x.val ∈ I.val.val}, fun _ _ hy le => I.val.property hy le⟩

def restore (A : Ideals J) (K : Ideals (Rest A)) : Above A := by
  let s : Set J := {x | x ∈ A.val ∨ ∃ h : x ∉ A.val, (⟨x,h⟩ : Rest A) ∈ K.val}
  refine ⟨⟨s,?_⟩,fun _ h => Or.inl h⟩
  rintro x y (hy | ⟨hy,mem⟩) le
  · exact Or.inl (A.property hy le)
  · by_cases hx : x ∈ A.val
    · exact Or.inl hx
    · exact Or.inr ⟨hx,K.property (x := ⟨x,hx⟩) mem le⟩

def residualIso (A : Ideals J) : Above A ≃o Ideals (Rest A) where
  toFun := restrict A
  invFun := restore A
  left_inv := by
    intro I
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change (x ∈ A.val ∨ ∃ _ : x ∉ A.val, x ∈ I.val.val) ↔ x ∈ I.val.val
    constructor
    · rintro (h | ⟨_,h⟩)
      · exact I.property h
      · exact h
    · intro h
      by_cases hx : x ∈ A.val
      · exact Or.inl hx
      · exact Or.inr ⟨hx,h⟩
  right_inv := by
    intro K
    apply Subtype.ext
    ext x
    change (x.val ∈ A.val ∨ ∃ h : x.val ∉ A.val, (⟨x.val,h⟩ : Rest A) ∈ K.val) ↔ x ∈ K.val
    simp [x.property]
  map_rel_iff' := by
    intro I H
    constructor
    · intro inc x hx
      by_cases ha : x ∈ A.val
      · exact H.property ha
      · exact inc (a := (⟨x,ha⟩ : Rest A)) hx
    · intro inc x hx
      exact inc hx

theorem residualCard [Fintype J] (A : Ideals J) [DecidablePred (· ∈ A.val)]
    [DecidablePred (· ∉ A.val)] :
    Fintype.card (Rest A) = Fintype.card J - Fintype.card {x // x ∈ A.val} := by
  have h := Fintype.card_subtype_compl (fun x => x ∈ A.val)
  exact h

#print axioms forces
#print axioms residualIso
#print axioms residualCard

end IrvingLeather.ForcedCut
