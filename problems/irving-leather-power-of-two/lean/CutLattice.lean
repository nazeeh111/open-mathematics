import Mathlib.Order.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

namespace IrvingLeather.CutLattice

variable {P E : Type*} [PartialOrder E]

/-- A chosen event on each participant's chain. Every distinct pair of
chosen events is incomparable, expressed by the equality implication. -/
structure Cut (uses : P → E → Prop) where
  pick : P → E
  incident : ∀ p, uses p (pick p)
  anti : ∀ p q, pick p ≤ pick q → pick p = pick q

variable {uses : P → E → Prop}
variable (chain : ∀ p x y, uses p x → uses p y → x ≤ y ∨ y ≤ x)
include chain

theorem allParticipants (A : Cut uses) (p q : P) (h : uses q (A.pick p)) :
    A.pick p = A.pick q := by
  rcases chain q _ _ h (A.incident q) with le | le
  · exact A.anti p q le
  · exact (A.anti q p le).symm

private theorem meetFacts (A B : Cut uses) (p : P) :
    ∃ x, (x = A.pick p ∨ x = B.pick p) ∧ x ≤ A.pick p ∧ x ≤ B.pick p := by
  rcases chain p _ _ (A.incident p) (B.incident p) with h | h
  · exact ⟨_, Or.inl rfl, le_rfl, h⟩
  · exact ⟨_, Or.inr rfl, h, le_rfl⟩

/-- The coordinatewise earlier choices again form a cut. -/
noncomputable def meet (A B : Cut uses) : Cut uses := by
  let x := fun p => (meetFacts chain A B p).choose
  have spec := fun p => (meetFacts chain A B p).choose_spec
  refine ⟨x, ?_, ?_⟩
  · intro p
    dsimp only [x]
    rcases (spec p).1 with h | h
    · exact h.symm ▸ A.incident p
    · exact h.symm ▸ B.incident p
  · intro p q hpq
    apply le_antisymm hpq
    rcases (spec p).1 with hp | hp
    · have eq := A.anti p q (hp ▸ hpq.trans (spec q).2.1)
      exact (spec q).2.1.trans (eq.symm.trans hp.symm).le
    · have eq := B.anti p q (hp ▸ hpq.trans (spec q).2.2)
      exact (spec q).2.2.trans (eq.symm.trans hp.symm).le

theorem meet_spec (A B : Cut uses) (p : P) :
    let x := (meet chain A B).pick p
    (x = A.pick p ∨ x = B.pick p) ∧ x ≤ A.pick p ∧ x ≤ B.pick p :=
  (meetFacts chain A B p).choose_spec

theorem greatest (A B C : Cut uses) (ha : ∀ p, C.pick p ≤ A.pick p)
    (hb : ∀ p, C.pick p ≤ B.pick p) (p : P) : C.pick p ≤ (meet chain A B).pick p := by
  rcases (meet_spec chain A B p).1 with h | h
  · rw [h]; exact ha p
  · rw [h]; exact hb p

/-- A least cut exists whenever all cut assignments occur on a finite,
nonempty list; duplicates in the list cause no problem. -/
theorem earliest (A : Cut uses) (xs : List (Cut uses))
    (cover : ∀ C : Cut uses, C = A ∨ C ∈ xs) :
    ∃ L : Cut uses, ∀ C : Cut uses, ∀ p, L.pick p ≤ C.pick p := by
  suffices aux : ∀ (ys : List (Cut uses)) (B : Cut uses), ∃ L : Cut uses,
      (∀ p, L.pick p ≤ B.pick p) ∧ ∀ C ∈ ys, ∀ p, L.pick p ≤ C.pick p by
    obtain ⟨L,hB,hs⟩ := aux xs A
    refine ⟨L, fun C => ?_⟩
    rcases cover C with rfl | h
    · exact hB
    · exact hs _ h
  intro ys
  induction ys with
  | nil => intro B; exact ⟨B, fun _ => le_rfl, by simp⟩
  | cons C cs ih =>
    intro B
    obtain ⟨L,h,hs⟩ := ih (meet chain B C)
    refine ⟨L, fun p => (h p).trans (meet_spec chain B C p).2.1, ?_⟩
    intro D hd p
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (h p).trans (meet_spec chain _ _ p).2.2
    · exact hs _ hd p

omit chain in
theorem earliest_unique (L K : Cut uses)
    (hL : ∀ C : Cut uses, ∀ p, L.pick p ≤ C.pick p)
    (hK : ∀ C : Cut uses, ∀ p, K.pick p ≤ C.pick p) : L = K := by
  have h : L.pick = K.pick := funext fun p => le_antisymm (hL K p) (hK L p)
  cases L
  cases K
  congr

theorem finiteEarliest [Finite P] [Finite E] (A : Cut uses) :
    ∃! L : Cut uses, ∀ C : Cut uses, ∀ p, L.pick p ≤ C.pick p := by
  classical
  letI := Fintype.ofFinite P
  letI := Fintype.ofFinite E
  have inject : Function.Injective (fun C : Cut uses => C.pick) := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    congr
  letI : Finite (Cut uses) := Finite.of_injective _ inject
  letI := Fintype.ofFinite (Cut uses)
  obtain ⟨L,h⟩ := earliest chain A Finset.univ.toList (by simp)
  exact ⟨L,h,fun K hK => earliest_unique K L hK h⟩

#print axioms finiteEarliest
#print axioms earliest
#print axioms earliest_unique
#print axioms meet
#print axioms greatest
end IrvingLeather.CutLattice
