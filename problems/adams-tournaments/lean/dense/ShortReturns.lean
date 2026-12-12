import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Finite separation and counting lemmas for short excursions.
The analytic implication from a large feedback arc set to the existence
of many disjoint excursions is outside this module. -/
namespace Adam.Dense
open Finset
variable {V : Type*}

/-- A directed excursion of length two or three, on vertices outside R.
The head and tail are in D and all intermediate vertices are outside D. -/
def shortReturn (A : V → V → Prop) (D R : Set V) : Prop :=
  ∃ a b, a ∈ D \ R ∧ b ∈ D \ R ∧ a ≠ b ∧
    ∃ w, w ∉ D ∧ w ∉ R ∧ A a w ∧
      (A w b ∨ ∃ z, z ∉ D ∧ z ∉ R ∧ z ≠ w ∧ A w z ∧ A z b)

/-- Hitting all short returns puts the surviving part between two parts
with only forward cross edges. This includes possibly empty outer parts. -/
theorem separate_short_returns (A : V → V → Prop) (D R : Set V)
    (tourn : ∀ i j, i ≠ j → (A i j ↔ ¬A j i))
    (two : ∃ a b, a ∈ D \ R ∧ b ∈ D \ R ∧ a ≠ b)
    (blocked : ¬ shortReturn A D R) :
    (∀ w, w ∉ D → w ∉ R →
      (∀ a ∈ D \ R, A w a) ∨ (∀ a ∈ D \ R, A a w)) ∧
    (∀ u v, u ∉ D → u ∉ R → v ∉ D → v ∉ R →
      (∀ a ∈ D \ R, A u a) → (∀ a ∈ D \ R, A a v) → A u v) := by
  classical
  constructor
  · intro w hw wr
    by_cases h : ∀ a ∈ D \ R, A w a
    · exact Or.inl h
    right
    obtain ⟨a, hbad⟩ := not_forall.mp h
    obtain ⟨ha, nwa⟩ := Classical.not_imp.mp hbad
    have aw : A a w := (tourn a w (fun e => hw (e ▸ ha.1))).mpr nwa
    intro b hb
    apply (tourn b w (fun e => hw (e ▸ hb.1))).mpr
    intro wb
    have ne : a ≠ b := by
      intro e
      exact nwa (e.symm ▸ wb)
    exact blocked ⟨a, b, ha, hb, ne, w, hw, wr, aw, Or.inl wb⟩
  · intro u v hu ur hv vr early late
    obtain ⟨a, b, ha, hb, ne⟩ := two
    have uv : u ≠ v := by
      intro e
      have au : A a u := e.symm ▸ late a ha
      exact (tourn a u (fun f => hu (f ▸ ha.1))).mp au (early a ha)
    apply (tourn u v uv).mpr
    intro vu
    exact blocked ⟨a, b, ha, hb, ne, v, hv, vr, late a ha,
      Or.inr ⟨u, hu, ur, uv, vu, early b hb⟩⟩

/-- Counting the covered letters or positions in a finite family. -/
theorem union_capacity {ι : Type*} [DecidableEq V] (I : Finset ι)
    (members : ι → Finset V) (d : ℕ) (cap : ∀ i ∈ I, (members i).card ≤ d) :
    (I.biUnion members).card ≤ I.card * d := by
  calc
    _ ≤ ∑ i ∈ I, (members i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, d := sum_le_sum cap
    _ = _ := by simp

/-- Each reserved vertex can meet at most two recorded words once the two
adjacent labels are included. At most one mark is left uncovered. -/
theorem distant_word_bound {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (R : Finset V) (meeting : V → Finset ι) (marks : Finset ι)
    (small : marks.card ≤ 1) (cap : ∀ v ∈ R, (meeting v).card ≤ 2)
    (cover : ∀ i ∈ I, i ∈ marks ∨ ∃ v ∈ R, i ∈ meeting v) :
    I.card ≤ 2 * R.card + 1 := by
  have h : I ⊆ (R.biUnion meeting) ∪ marks := by
    intro i hi
    rcases cover i hi with marked | hit
    · exact mem_union_right _ marked
    · exact mem_union_left _ (mem_biUnion.mpr hit)
  have a := card_le_card h
  have b := card_union_le (R.biUnion meeting) marks
  have c := union_capacity R meeting 2 cap
  omega

end Adam.Dense
