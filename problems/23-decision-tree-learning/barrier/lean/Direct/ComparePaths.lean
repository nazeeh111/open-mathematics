import Direct.CompareEdge

/-! All assignments before the first test of a given coordinate. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

abbrev Pattern (I : Type) := Finset (I × Bool)

def matchesPins (A : Pattern I) (x : Input I) : Prop :=
  ∀ i b, (i,b) ∈ A → x i = b

def apartPins (A B : Pattern I) : Prop :=
  ∃ i b, (i,b) ∈ A ∧ (i,!b) ∈ B

def prefixes (j : I) : DT I → Finset (Pattern I)
  | .leaf _ => ∅
  | .ask i l r => if i = j then {∅} else
      (prefixes j l).image (insert (i,false)) ∪ (prefixes j r).image (insert (i,true))

def uses (j : I) : DT I → ℕ
  | .leaf _ => 0
  | .ask i l r => uses j l + uses j r + if i = j then 1 else 0

theorem occurrence_bound (t : DT I) (j : I) :
    (prefixes j t).card ≤ uses j t := by
  induction t with
  | leaf => simp [uses,prefixes]
  | ask i l r hl hr =>
    by_cases e : i = j
    · simp [prefixes,uses,e]
    simp only [prefixes,uses,if_neg e,Nat.add_zero]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans hl) (card_image_le.trans hr))

theorem unasked (t : DT I) {j : I} {A : Pattern I} (p : A ∈ prefixes j t) (b : Bool) :
    (j,b) ∉ A := by
  induction t generalizing A with
  | leaf => simp [prefixes] at p
  | ask i l r hl hr =>
    rw [prefixes] at p
    by_cases e : i = j
    · rw [if_pos e,mem_singleton] at p
      simp [p]
    rw [if_neg e,mem_union] at p
    rcases p with u|v
    · obtain ⟨B,q,rfl⟩ := mem_image.mp u
      simp [Ne.symm e,hl q]
    obtain ⟨B,q,rfl⟩ := mem_image.mp v
    simp [Ne.symm e,hr q]

theorem on_path (t : DT I) {j : I} {x y : Input I}
    (neighbors : ∀ i, i ≠ j → x i = y i) (diff : t.run x ≠ t.run y) :
    ∃ A ∈ prefixes j t, matchesPins A x := by
  induction t with
  | leaf => exact (diff rfl).elim
  | ask i l r hl hr =>
    rw [prefixes]
    by_cases e : i = j
    · exact ⟨∅,by simp [e],by simp [matchesPins]⟩
    rw [if_neg e]
    rw [Tree.run,Tree.run,← neighbors i e] at diff
    cases b : x i
    · simp only [b,Bool.false_eq_true,if_false] at diff
      obtain ⟨A,q,a⟩ := hl diff
      refine ⟨insert (i,false) A,mem_union_left _ (mem_image_of_mem _ q),?_⟩
      intro k d hd
      rcases mem_insert.mp hd with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact b
      exact a _ _ h
    simp only [b,if_true] at diff
    obtain ⟨A,q,a⟩ := hr diff
    refine ⟨insert (i,true) A,mem_union_right _ (mem_image_of_mem _ q),?_⟩
    intro k d hd
    rcases mem_insert.mp hd with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact b
    exact a _ _ h

end Direct.Compare
