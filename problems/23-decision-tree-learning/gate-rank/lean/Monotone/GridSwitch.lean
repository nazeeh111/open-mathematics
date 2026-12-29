import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

/-! The switch example. A full row suffices for every column. Avoiding
all triples with two entries in one row forces the remaining set to
lie in a single row or to contain at most one point per row. -/
namespace CubeTree.GridSwitch
open Finset
variable {I : Type}

def row (v : I × I → Prop) := ∃ i, ∀ j, v (i,j)
def columns (v : I × I → Prop) := ∀ j, ∃ i, v (i,j)
def test (b : Bool) (v : I × I → Prop) :=
  if b then columns v else row v

theorem ordered (v : I × I → Prop) (h : row v) : columns v := by
  obtain ⟨i,hi⟩ := h
  exact fun j => ⟨i,hi j⟩

theorem increasing {x y : I × I → Prop} {a b : Bool}
    (inc : ∀ u, x u → y u) (le : a ≤ b) : test a x → test b y := by
  have lift : row x → row y := by
    rintro ⟨i,h⟩
    exact ⟨i,fun j => inc _ (h j)⟩
  have up : columns x → columns y := by
    intro h j
    obtain ⟨i,hi⟩ := h j
    exact ⟨i,inc _ hi⟩
  cases a <;> cases b
  · exact lift
  · exact fun h => ordered y (lift h)
  · exact False.elim ((by decide : ¬ true ≤ false) le)
  · exact up

/-- The first two positions are in the same row. The third lies outside it. -/
def Clean (S : Finset (I × I)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.1 = y.1 → ∀ z ∈ S, z.1 = x.1

theorem oneSide [Fintype I] (S : Finset (I × I)) (no : Clean S) :
    S.card ≤ Fintype.card I := by
  classical
  by_cases h : Set.InjOn Prod.fst (↑S : Set (I × I))
  · rw [← card_image_of_injOn h]
    exact card_le_univ _
  · unfold Set.InjOn at h
    push_neg at h
    obtain ⟨x,hx,y,hy,rows,ne⟩ := h
    have same := no x hx y hy ne rows
    have inj : Set.InjOn Prod.snd (↑S : Set (I × I)) := by
      intro a ha b hb eq
      exact Prod.ext ((same a ha).trans (same b hb).symm) eq
    rw [← card_image_of_injOn inj]
    exact card_le_univ _

theorem price [Fintype I] [DecidableEq I] (J : Finset (I × I))
    (no : Clean (univ \ J)) : Fintype.card I ^ 2 ≤ J.card + Fintype.card I := by
  have h := card_sdiff_add_card_eq_card (subset_univ J)
  rw [card_univ, Fintype.card_prod] at h
  have small := oneSide _ no
  rw [pow_two]
  omega

theorem onePoint {x y : I × I} (a : x.1 = y.1) (b : x.2 = y.2) : x = y :=
  Prod.ext a b

end CubeTree.GridSwitch
