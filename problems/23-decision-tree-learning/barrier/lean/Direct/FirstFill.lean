import Direct.FirstMajor

/-! Maximum initial vacancies for an ordered sweep by faces of bounded codimension. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Fill

variable {n d m : ℕ}

/-- A sweep by faces of codimension at most d. At time i the
vacancies first encountered on face i must fit the allowance. -/
def fits (o : Full n d) (V : Finset (Point n)) (m : ℕ) :=
  ∀ i, (V ∩ region o i).card ≤ m

theorem upper (o : Full n d) (bound : m ≤ 2^n)
    (V : Finset (Point n)) (h : fits o V m) :
    V.card ≤ limit n d m := by
  rw [← Fintype.card_coe V]
  apply sparse (Subtype.val_injective (p := fun u => u ∈ V)) (o.onSet Subtype.val) bound
  intro i
  apply le_trans _ (h i)
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro u hu
  have hi := mem_region.mp hu
  exact mem_inter.mpr ⟨u.property,mem_region.mpr hi⟩

theorem possible (o : Full n d) (m : ℕ) :
    ∃ V, fits o V m ∧ V.card = capped o (names o) m := by
  have choice : ∀ i, ∃ B ⊆ region o i, B.card = min (region o i).card m :=
    fun _ => exists_subset_card_eq (min_le_left _ _)
  choose B sub size using choice
  have sep : ((names o) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro u hi hj
    exact ne ((mem_region.mp (sub i hi)).symm.trans (mem_region.mp (sub j hj)))
  refine ⟨(names o).biUnion B,?_,?_⟩
  · intro i
    apply le_trans _ ((size i).le.trans (min_le_right _ _))
    apply card_le_card
    intro u hu
    obtain ⟨any,here⟩ := mem_inter.mp hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp any
    have eq := (mem_region.mp (sub j hj)).symm.trans (mem_region.mp here)
    exact eq ▸ hj
  rw [card_biUnion sep,capped]
  exact sum_congr rfl (fun i _ => size i)

/-- Maximum number of initial vacancies in a complete first-visit sweep. -/
theorem attained (d : ℕ) (bound : m ≤ 2^n) :
    ∃ V, fits (Scan.list n d) V m ∧ V.card = limit n d m := by
  rw [← exact_cap d bound]
  exact possible _ _
end Fill

end Direct.First
