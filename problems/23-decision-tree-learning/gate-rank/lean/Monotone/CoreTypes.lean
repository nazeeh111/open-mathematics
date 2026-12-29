import Monotone.Opposite
import Mathlib.Data.Finset.Powerset

/-! Finite combinatorial steps of the proof of the two forms.
The hypotheses record what deletion, contraction and the witnesses give.
This file does not assume any characterization of mixed restrictions. -/
namespace CubeTree.Orient
open Finset
variable {I : Type}

def Together (B : Finset I → Prop) (i j : I) :=
  ∃ A, B A ∧ i ∈ A ∧ j ∈ A

/-- If deleting a core point leaves all bases of the given rank and
contracting leaves every possible base on nonloops, a missing base
forces a parallel partner. -/
theorem partner (B : Finset I → Prop) (E : Finset I) (r : ℕ) (i : I)
    (gap : ∃ A ⊆ E, A.card = r ∧ ¬ B A)
    (del : ∀ A ⊆ E, A.card = r → i ∉ A → B A)
    (con : ∀ A ⊆ E, A.card = r → i ∈ A →
       (∀ j ∈ A, j ≠ i → Together B i j) → B A) :
    ∃ j ∈ E, j ≠ i ∧ ¬ Together B i j := by
  obtain ⟨A,s,c,absentBase⟩ := gap
  have ia : i ∈ A := by
    by_contra no
    exact absentBase (del A s c no)
  by_contra bad
  apply absentBase
  apply con A s c ia
  intro j hji ne
  by_contra apart
  exact bad ⟨j,s hji,ne,apart⟩

variable [DecidableEq I]

/-- On deleting the point the remaining family is uniform of rank at
least two. Parallelism is transitive on distinct nonloops. -/
theorem onePartner (B : Finset I → Prop) (E : Finset I) (r : ℕ) (i : I)
    (two : 2 ≤ r) (room : r ≤ (E.erase i).card)
    (del : ∀ A ⊆ E, A.card = r → i ∉ A → B A)
    {y z : I} (hy : y ∈ E.erase i) (hz : z ∈ E.erase i)
    (par : ¬ Together B y z) : y = z := by
  by_contra ne
  have pair : ({y,z} : Finset I) ⊆ E.erase i :=
    insert_subset hy (singleton_subset_iff.mpr hz)
  have small : ({y,z} : Finset I).card ≤ r := by simpa [ne] using two
  obtain ⟨A,inc,sub,count⟩ := Finset.exists_subsuperset_card_eq pair small room
  have no : i ∉ A := fun hi => (mem_erase.mp (sub hi)).1 rfl
  exact par ⟨A,del A (sub.trans (erase_subset _ _)) count no,
    inc (by simp),inc (by simp)⟩

/-- Each third switch in a cross slice is relevant or absent together
with all five other ordered choices of the high and low pivots. -/
theorem hexagon {a b c d e f : Prop} (ab : a ↔ b) (cd : c ↔ d) (ef : e ↔ f)
    (bc : b ↔ c) (de : d ↔ e) (fa : f ↔ a) :
    (a ∧ b ∧ c ∧ d ∧ e ∧ f) ∨ (¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ ¬f) := by
  by_cases h : a
  · have hb := ab.mp h
    have hc := bc.mp hb
    have hd := cd.mp hc
    exact Or.inl ⟨h,hb,hc,hd,de.mp hd,fa.mpr h⟩
  · have hb : ¬ b := fun u => h (ab.mpr u)
    have hc : ¬ c := fun u => hb (bc.mpr u)
    have hd : ¬ d := fun u => hc (cd.mpr u)
    exact Or.inr ⟨h,hb,hc,hd,fun u => h (fa.mp (ef.mp u)),fun u => h (fa.mp u)⟩

/-- The two kinds of core together leave at least three switches.
If either core has size two, after removing any one switch the others
have the same type. The rank calculation supplies the latter premise. -/
theorem sameType (E T U A B : Finset I) (large : 7 ≤ E.card)
    (cover : E ⊆ (T ∪ U) ∪ (A ∪ B))
    (t : T.card ≤ 2) (u : U.card ≤ 2)
    (align : 2 ≤ T.card ∨ 2 ≤ U.card →
      ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ A ∪ B, x ≠ a → x ≠ b → False) :
    3 ≤ A.card ∨ 3 ≤ B.card := by
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have c := card_union_le T U
  have s := card_union_le A B
  by_cases both : 2 ≤ T.card ∨ 2 ≤ U.card
  · by_cases aa : A.Nonempty
    · by_cases bb : B.Nonempty
      · obtain ⟨a,ha⟩ := aa
        obtain ⟨b,hb⟩ := bb
        have few : A ∪ B ⊆ ({a,b} : Finset I) := by
          intro x h
          by_cases e : x = a
          · simp [e]
          by_cases d : x = b
          · simp [d]
          exact False.elim (align both a ha b hb x h e d)
        have eq := (card_le_card few).trans (card_insert_le a {b})
        rw [card_singleton] at eq
        omega
      · have z : B.card = 0 := by simp [not_nonempty_iff_eq_empty.mp bb]
        omega
    · have z : A.card = 0 := by simp [not_nonempty_iff_eq_empty.mp aa]
      omega
  · omega

end CubeTree.Orient
