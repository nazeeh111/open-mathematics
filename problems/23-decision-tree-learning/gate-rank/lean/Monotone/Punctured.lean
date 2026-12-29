import Monotone.BaseWindow

/-! Matroid witnesses for the two opposite patterns. The first test is
dependence after removing one base from a uniform matroid. The second
has one loop and one circuit on the other positions. -/
namespace CubeTree.Orient
open Finset Augment
variable {I : Type} [DecidableEq I]

def punctured (B X : Finset I) : Prop :=
  X.card ≤ B.card ∧ X ≠ B

omit [DecidableEq I] in
theorem puncturedDown (B : Finset I) : Down (punctured B) := by
  intro X Y sub ok
  refine ⟨(card_le_card sub).trans ok.1,?_⟩
  rintro rfl
  exact ok.2 (eq_of_subset_of_card_le sub ok.1).symm

theorem puncturedExchange (B : Finset I) : Exchange (punctured B) := by
  intro X Y _ hY lt
  obtain ⟨i,iy,ix⟩ := Finset.not_subset.mp
    (show ¬ Y ⊆ X from fun h => (not_le.mpr lt) (card_le_card h))
  have bound := hY.1
  have room : X.card+1 ≤ B.card := by omega
  by_cases same : insert i X = B
  · obtain ⟨j,jy,jb⟩ := Finset.not_subset.mp (show ¬ Y ⊆ B by
      intro sub
      have eq := congrArg Finset.card same
      rw [card_insert_of_not_mem ix] at eq
      exact hY.2 (eq_of_subset_of_card_le sub (by omega)))
    have jx : j ∉ X := fun jh => jb (same ▸ (mem_insert_of_mem jh))
    refine ⟨j,mem_sdiff.mpr ⟨jy,jx⟩,?_,fun h => jb (h ▸ mem_insert_self j X)⟩
    rwa [card_insert_of_not_mem jx]
  · refine ⟨i,mem_sdiff.mpr ⟨iy,ix⟩,?_,same⟩
    rwa [card_insert_of_not_mem ix]

omit [DecidableEq I] in
theorem extraTest (B X : Finset I) :
    ¬ punctured B X ↔ B.card + 1 ≤ X.card ∨ X = B := by
  unfold punctured
  by_cases eq : X = B
  · simp [eq]
  simp [eq]
  omega

def rimInd (Y X : Finset I) : Prop := X ⊆ Y ∧ X.card < Y.card

omit [DecidableEq I] in
theorem rimDown (Y : Finset I) : Down (rimInd Y) := by
  intro X Z sub ok
  exact ⟨sub.trans ok.1,lt_of_le_of_lt (card_le_card sub) ok.2⟩

theorem rimExchange (Y : Finset I) : Exchange (rimInd Y) := by
  intro X Z hx hz lt
  obtain ⟨i,iz,ix⟩ := Finset.not_subset.mp
    (show ¬ Z ⊆ X from fun h => (not_le.mpr lt) (card_le_card h))
  refine ⟨i,mem_sdiff.mpr ⟨iz,ix⟩,insert_subset (hz.1 iz) hx.1,?_⟩
  rw [card_insert_of_not_mem ix]
  exact lt_of_le_of_lt lt hz.2

theorem rimTest {i : I} {Y X : Finset I} (out : i ∉ Y)
    (sub : X ⊆ insert i Y) : ¬ rimInd Y X ↔ i ∈ X ∨ Y ⊆ X := by
  constructor
  · intro bad
    by_cases h : i ∈ X
    · exact Or.inl h
    have inside : X ⊆ Y := by
      intro j jx
      exact (mem_insert.mp (sub jx)).resolve_left (fun e => h (e ▸ jx))
    have notSmall : ¬ X.card < Y.card := fun small => bad ⟨inside,small⟩
    exact Or.inr (eq_of_subset_of_card_le inside (le_of_not_gt notSmall)).ge
  · rintro (hi | full) ok
    · exact out (ok.1 hi)
    · exact (not_le.mpr ok.2) (card_le_card full)

end CubeTree.Orient
