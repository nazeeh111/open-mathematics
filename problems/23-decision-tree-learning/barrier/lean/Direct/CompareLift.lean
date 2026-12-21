import Direct.CompareCut

/-! Global occurrence masks control the local cost at each original test. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

def embeds (t : DT I) (P : Pattern I) (u : DT I) :=
  (∀ x, matchesPins P x → t.run x = u.run x) ∧
    (∀ j, (∀ b, (j,b) ∉ P) → ∀ A ∈ prefixes j u, P ∪ A ∈ prefixes j t)

theorem root (t : DT I) : embeds t ∅ t := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro _ _ _ u
  simpa only [empty_union] using u

theorem enter {t l r : DT I} {i : I} {P : Pattern I}
    (ok : embeds t P (.ask i l r)) (b : Bool) :
    embeds t (insert (i,b) P) (if b then r else l) := by
  constructor
  · intro x h
    obtain ⟨v,u⟩ := (branch_case _ _ _ _).mp h
    rw [ok.1 x u,Tree.run,v]
    cases b <;> rfl
  intro j fresh A mem
  have diff : i ≠ j := by
    rintro rfl
    exact fresh b (mem_insert_self _ _)
  have fr (d : Bool) : (j,d) ∉ P := fun z => fresh d (mem_insert_of_mem z)
  have m : insert (i,b) A ∈ prefixes j (.ask i l r) := by
    rw [prefixes,if_neg diff]
    cases b
    · exact mem_union_left _ (mem_image_of_mem _ mem)
    exact mem_union_right _ (mem_image_of_mem _ mem)
  simpa only [insert_union,union_insert] using ok.2 j fr _ m

variable [Fintype I]

theorem lift_active {t u : DT I} {P : Pattern I} {j : I} (ok : embeds t P u)
    (fresh : ∀ b, (j,b) ∉ P) : active t j P = active u j P := by
  ext x
  simp only [active,mem_filter,mem_univ,true_and]
  by_cases a : matchesPins P x
  · change (matchesPins P x ∧ t.run x ≠ t.run (turn j x)) ↔
      (matchesPins P x ∧ u.run x ≠ u.run (turn j x))
    rw [ok.1 x a,ok.1 _ ((subset_case fresh x).mpr a)]
  simp only [a,false_and]

theorem cover_all {t : DT I} {D : Family I} {K : ℕ}
    (cover : ∀ j, ∀ P ∈ prefixes j t, K < (active t j P).card → D P)
    {P : Pattern I} (u : DT I) (place : embeds t P u)
    (clean : feasible (fun _ => True) P u) : adequate D K P u := by
  induction u generalizing P with
  | leaf => trivial
  | ask i l r hl hr =>
    rw [feasible] at clean
    obtain ⟨_,fresh,a,b⟩ := clean
    rw [adequate]
    refine ⟨fresh,?_,hl (enter place false) a,hr (enter place true) b⟩
    rw [← lift_active place fresh]
    have hit := place.2 i fresh ∅ (by simp [prefixes])
    rw [union_empty] at hit
    exact or_iff_not_imp_right.mpr (fun h => cover _ _ hit (lt_of_not_ge h))

end Direct.Compare
