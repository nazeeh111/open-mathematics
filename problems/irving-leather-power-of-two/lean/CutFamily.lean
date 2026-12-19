import CutLattice
import Mathlib.Data.Set.Lattice

namespace IrvingLeather.CutLattice

variable {P E : Type*} [PartialOrder E] {uses : P → E → Prop}

def past (C : Cut uses) : Set E := {e | ∃ p, e ≤ C.pick p}

variable (chain : ∀ p x y, uses p x → uses p y → x ≤ y ∨ y ≤ x)
include chain

theorem past_iff (C : Cut uses) {p : P} {e : E} (h : uses p e) :
    e ∈ past C ↔ e ≤ C.pick p := by
  constructor
  · rintro ⟨q,hq⟩
    rcases chain p _ _ h (C.incident p) with a|a
    · exact a
    · exact hq.trans (C.anti p q (a.trans hq)).symm.le
  · exact fun he => ⟨p, he⟩

theorem subset_past (A B : Cut uses) :
    past A ⊆ past B ↔ ∀ p, A.pick p ≤ B.pick p := by
  constructor
  · intro h p
    exact (past_iff chain B (A.incident p)).mp (h ⟨p,le_rfl⟩)
  · rintro h e ⟨p,hp⟩
    exact ⟨p, hp.trans (h p)⟩

theorem past_inj : Function.Injective (past (uses := uses)) := by
  intro A B h
  have hf : A.pick = B.pick := funext fun p => le_antisymm
    ((subset_past chain A B).mp h.le p) ((subset_past chain B A).mp h.ge p)
  cases A
  cases B
  congr

private theorem joinFacts (A B : Cut uses) (p : P) :
    ∃ x, (x = A.pick p ∨ x = B.pick p) ∧ A.pick p ≤ x ∧ B.pick p ≤ x := by
  rcases chain p _ _ (A.incident p) (B.incident p) with h|h
  · exact ⟨_, Or.inr rfl, h, le_rfl⟩
  · exact ⟨_, Or.inl rfl, le_rfl, h⟩

noncomputable def join (A B : Cut uses) : Cut uses := by
  let x := fun p => (joinFacts chain A B p).choose
  have spec := fun p => (joinFacts chain A B p).choose_spec
  refine ⟨x, ?_, ?_⟩
  · intro p
    dsimp only [x]
    rcases (spec p).1 with h | h
    · exact h.symm ▸ A.incident p
    · exact h.symm ▸ B.incident p
  · intro p q hpq
    apply le_antisymm hpq
    rcases (spec q).1 with h | h
    · have eq := A.anti p q (h ▸ ((spec p).2.1.trans hpq))
      exact (h.trans eq.symm).le.trans (spec p).2.1
    · have eq := B.anti p q (h ▸ ((spec p).2.2.trans hpq))
      exact (h.trans eq.symm).le.trans (spec p).2.2

theorem join_spec (A B : Cut uses) (p : P) :
    let x := (join chain A B).pick p
    (x = A.pick p ∨ x = B.pick p) ∧ A.pick p ≤ x ∧ B.pick p ≤ x :=
  (joinFacts chain A B p).choose_spec

theorem past_meet (total : ∀ e, ∃ p, uses p e) (A B : Cut uses) :
    past (meet chain A B) = past A ∩ past B := by
  ext e
  obtain ⟨p,hp⟩ := total e
  rw [Set.mem_inter_iff, past_iff chain _ hp, past_iff chain A hp, past_iff chain B hp]
  obtain ⟨eq,hA,hB⟩ := meet_spec chain A B p
  refine ⟨fun h => ⟨h.trans hA, h.trans hB⟩, ?_⟩
  intro h
  rcases eq with eq|eq
  · exact h.1.trans eq.ge
  · exact h.2.trans eq.ge

theorem past_join (A B : Cut uses) :
    past (join chain A B) = past A ∪ past B := by
  ext e
  constructor
  · rintro ⟨p,h⟩
    rcases (join_spec chain A B p).1 with eq|eq
    · exact Or.inl ⟨p,h.trans eq.le⟩
    · exact Or.inr ⟨p,h.trans eq.le⟩
  · rintro (⟨p,h⟩|⟨p,h⟩)
    · exact ⟨p,h.trans (join_spec chain A B p).2.1⟩
    · exact ⟨p,h.trans (join_spec chain A B p).2.2⟩

#print axioms past_inj
#print axioms past_meet
#print axioms past_join
end IrvingLeather.CutLattice
