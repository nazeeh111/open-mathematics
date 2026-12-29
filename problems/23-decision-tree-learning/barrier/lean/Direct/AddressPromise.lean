import Direct.AddressRecovery

/-!
# The promise stated using comparable addresses and pivotal positions
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

/-- A fixed control word realizes a nonconstant function of the data. -/
def Live (f : Finset I → Prop) (C A : Finset I) : Prop :=
  (∃ Y, Disjoint Y C ∧ f (A ∪ Y)) ∧ (∃ Z, Disjoint Z C ∧ ¬ f (A ∪ Z))

def Comparable (f : Finset I → Prop) (C : Finset I) : Prop :=
  ∀ A B, A ⊆ B → B ⊆ C → Live f C A → Live f C B →
    ∀ Y, Disjoint Y C → (f (A ∪ Y) ↔ f (B ∪ Y))

theorem flat_iff (inc : Monotone f) : Flat f C ↔ Comparable f C := by
  constructor
  · intro h A B ab bc l r
    rcases h A B ab bc with yes|neg|eq
    · obtain ⟨Z,_,z⟩ := r.2
      exact (z (inc subset_union_left yes)).elim
    · obtain ⟨Z,a,z⟩ := l.1
      exact (neg _ a z).elim
    · exact eq
  · intro h A B ab bc
    by_cases yes : f B
    · exact .inl yes
    apply Or.inr
    by_cases zero : ∀ Y, Disjoint Y C → ¬ f (A ∪ Y)
    · exact .inl zero
    push_neg at zero
    obtain ⟨Z,z,p⟩ := zero
    have hi : f (B ∪ Z) := inc (union_subset_union ab Subset.rfl) p
    have lo : ¬f A := fun a => yes (inc ab a)
    exact .inr (h A B ab bc
      ⟨⟨Z,z,p⟩,⟨∅,by simp,by simpa using lo⟩⟩
      ⟨⟨Z,z,hi⟩,⟨∅,by simp,by simpa using yes⟩⟩)

/-- A position of the data has an edge with opposite labels in this section. -/
def Essential (f : Finset I → Prop) (C A : Finset I) (i : I) : Prop :=
  i ∉ C ∧ ∃ Y, Disjoint Y C ∧ i ∉ Y ∧ ¬f (A ∪ Y) ∧ f (A ∪ insert i Y)

def active [Fintype I] (f : Finset I → Prop) (C A : Finset I) : Finset I :=
  univ.filter (Essential f C A)

theorem active_reads [Fintype I] (inc : Monotone f) (A : Finset I)
    (h : Disjoint X C) :
    f (A ∪ X) ↔ f (A ∪ (X ∩ active f C A)) := by
  refine ⟨fun pos => ?_, inc (union_subset_union Subset.rfl inter_subset_left)⟩
  obtain ⟨D,s,p⟩ := shrink (f := fun Y => f (A ∪ Y)) (S := X) pos
  have sub : D ⊆ active f C A := by
    intro z hz
    have sep := Disjoint.mono_left s h
    refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mp sep hz,D.erase z,
      Disjoint.mono_left (erase_subset _ _) sep,by simp,p.loss hz,?_⟩
    rw [insert_erase hz]
    exact p.1
  exact inc (union_subset_union Subset.rfl (subset_inter s sub)) p.1

theorem width_cap [Fintype I] (inc : Monotone f) {w : ℕ}
    (cap : ∀ A ⊆ C, (active f C A).card ≤ w) : Width f C w := by
  intro A a
  refine ⟨active f C A,?_,cap A a,fun _ d => active_reads inc _ d⟩
  exact disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1

/-- Learning from a membership predicate. There is a single output even
when there are several possible hidden addresses. The existential
decomposition is a hypothesis about the input, never an additional oracle. -/
theorem hidden [Fintype I] (k w : ℕ) (f : Finset I → Prop) (inc : Monotone f)
    (promise : ∃ C : Finset I, C.card ≤ k ∧ Comparable f C ∧
        ∀ A ⊆ C, (active f C A).card ≤ w) :
    ∃ t, learn w k f univ = some t ∧ (∀ X, t.eval X ↔ f X) ∧
      t.fresh univ ∧ t.depth ≤ k+w ∧ t.leaves ≤ 2^(k+w) := by
  obtain ⟨B,n,h,u⟩ := promise
  exact recovery k w f inc ⟨B,n,(flat_iff inc).mpr h,width_cap inc u⟩

end Direct.Address
