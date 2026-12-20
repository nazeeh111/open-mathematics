import GateIdeals
import Mathlib.Data.Fintype.Card

namespace IrvingLeather.CutLattice
variable {P E : Type*} [PartialOrder E] {uses : P → E → Prop}

/-- One may restrict the selected events, e.g. to swaps, while still
forming the inclusive past in the entire order. -/
def permitted (uses : P → E → Prop) (A : Set E) :=
  {C : Cut uses // ∀ p, C.pick p ∈ A}

def collection (uses : P → E → Prop) (A : Set E) : Set (Set E) :=
  Set.range (fun C : permitted uses A => past C.val)

variable (chain : ∀ p x y, uses p x → uses p y → x ≤ y ∨ y ≤ x)
variable (total : ∀ e, ∃ p, uses p e) (A : Set E)

include chain in
theorem union_mem : ∀ X ∈ collection uses A, ∀ Y ∈ collection uses A,
    X ∪ Y ∈ collection uses A := by
  rintro X ⟨C,rfl⟩ Y ⟨D,rfl⟩
  refine ⟨⟨join chain C.val D.val,?_⟩,past_join chain C.val D.val⟩
  intro p
  rcases (join_spec chain C.val D.val p).1 with h|h
  · rw [h]; exact C.property p
  · rw [h]; exact D.property p

include chain total in
theorem inter_mem : ∀ X ∈ collection uses A, ∀ Y ∈ collection uses A,
    X ∩ Y ∈ collection uses A := by
  rintro X ⟨C,rfl⟩ Y ⟨D,rfl⟩
  refine ⟨⟨meet chain C.val D.val,?_⟩,past_meet chain total C.val D.val⟩
  intro p
  rcases (meet_spec chain C.val D.val p).1 with h|h
  · rw [h]; exact C.property p
  · rw [h]; exact D.property p

variable {z : ℕ} (L : Path (collection uses A) z)

def Lower (I : Set (Fin z)) : Prop :=
  ∀ i j, L.prior i j → j ∈ I → i ∈ I

def passed (C : permitted uses A) : {I // Lower A L I} :=
  ⟨L.passes (past C.val),fun _ _ h => h _ ⟨C,rfl⟩⟩

include chain total in
theorem cut_bijective : Function.Bijective (passed A L) := by
  have u := union_mem chain A
  have t := inter_mem chain total A
  constructor
  · intro C D h
    apply Subtype.ext
    apply past_inj chain
    exact L.passes_inj u t ⟨C,rfl⟩ ⟨D,rfl⟩ (congrArg Subtype.val h)
  · rintro ⟨I,hI⟩
    obtain ⟨_,⟨C,rfl⟩,h⟩ := (L.passes_iff u t I).mpr hI
    exact ⟨C,Subtype.ext h⟩

/-- Cut assignments with permitted picks correspond exactly to lower
sets for the implication order on any saturated chain of their pasts. -/
noncomputable def cutEquiv :
    permitted uses A ≃ {I // Lower A L I} :=
  Equiv.ofBijective (passed A L) (cut_bijective chain total A L)

include chain total in
theorem cut_count [Fintype (permitted uses A)] [Fintype {I // Lower A L I}] :
    Fintype.card (permitted uses A) = Fintype.card {I // Lower A L I} :=
  Fintype.card_congr (cutEquiv chain total A L)

#print axioms union_mem
#print axioms inter_mem
#print axioms cut_bijective
#print axioms cut_count
end IrvingLeather.CutLattice
