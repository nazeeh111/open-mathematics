import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# The two boundaries fit in every exact tree

A word is the set of its one positions. The leaf number is computed by
offsetting each right subtree by the size of its left sibling. Inputs
with the same leaf number also agree there on their meet and join.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Ordered
variable {I : Type} {f : Finset I → Prop} {x y : Finset I}

def First (f : Finset I → Prop) (x : Finset I) : Prop :=
  f x ∧ ∀ y, y ⊆ x → f y → y = x

def Last (f : Finset I → Prop) (x : Finset I) : Prop :=
  ¬ f x ∧ ∀ y, x ⊆ y → ¬ f y → y = x

def lows [Fintype I] (f : Finset I → Prop) := univ.filter (First f)
def highs [Fintype I] (f : Finset I → Prop) := univ.filter (Last f)

theorem first_exists (yes : f x) : ∃ a, a ⊆ x ∧ First f a := by
  let S := x.powerset.filter f
  have mem : x ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,yes⟩
  obtain ⟨a,ha,best⟩ := exists_min_image S card ⟨x,mem⟩
  obtain ⟨le,ok⟩ := mem_filter.mp ha
  have hx := mem_powerset.mp le
  refine ⟨a,hx,ok,fun y yl yn => eq_of_subset_of_card_le yl ?_⟩
  exact best _ (mem_filter.mpr ⟨mem_powerset.mpr (yl.trans hx),yn⟩)

theorem last_exists [Fintype I] (no : ¬ f x) : ∃ a, x ⊆ a ∧ Last f a := by
  let S := univ.filter (fun y : Finset I => x ⊆ y ∧ ¬ f y)
  obtain ⟨a,ha,best⟩ := exists_max_image S card
    ⟨x,mem_filter.mpr ⟨mem_univ _,Subset.rfl,no⟩⟩
  obtain ⟨_,le,ok⟩ := mem_filter.mp ha
  refine ⟨a,le,ok,fun y yl yn => (eq_of_subset_of_card_le yl ?_).symm⟩
  exact best _ (mem_filter.mpr ⟨mem_univ _,le.trans yl,yn⟩)

inductive Tree (I : Type)
  | leaf (answer : Prop)
  | node (i : I) (lo hi : Tree I)

namespace Tree

def size : Tree I → ℕ
  | .leaf _ => 1
  | .node _ l r => l.size + r.size

def read : Tree I → Finset I → Prop
  | .leaf b, _ => b
  | .node i l r, z => if i ∈ z then r.read z else l.read z

def index : Tree I → Finset I → ℕ
  | .leaf _, _ => 0
  | .node i l r, z => if i ∈ z then l.size + r.index z else l.index z

theorem bounded (t : Tree I) (z : Finset I) : t.index z < t.size := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node i l r hl hr =>
    by_cases h : i ∈ z <;> simp only [index,size,h,if_true,if_false] <;> omega

theorem interval {t : Tree I} (eq : t.index x = t.index y) :
    (t.read x ↔ t.read y) ∧ (t.read (x ∩ y) ↔ t.read x) ∧
    (t.read (x ∪ y) ↔ t.read x) := by
  induction t with
  | leaf => simp [read]
  | node i l r hl hr =>
    have bx := l.bounded x
    have by' := l.bounded y
    by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> simp [index,a,b] at eq
    · simpa [read,a,b] using hr eq
    · omega
    · omega
    · simpa [read,a,b] using hl eq

theorem distinct {t : Tree I} (exactly : ∀ z, t.read z ↔ f z)
    (hx : First f x ∨ Last f x) (hy : First f y ∨ Last f y)
    (eq : t.index x = t.index y) : x = y := by
  obtain ⟨agree,meet,join⟩ := interval eq
  simp only [exactly] at agree meet join
  rcases hx with a|a <;> rcases hy with b|b
  · have h := meet.mpr a.1
    exact (a.2 _ inter_subset_left h).symm.trans (b.2 _ inter_subset_right h)
  · exact (b.1 (agree.mp a.1)).elim
  · exact (a.1 (agree.mpr b.1)).elim
  · have h := mt join.mp a.1
    exact (a.2 _ subset_union_left h).symm.trans (b.2 _ subset_union_right h)

theorem boundary [Fintype I] {t : Tree I} (exactly : ∀ z, t.read z ↔ f z) :
    (lows f).card + (highs f).card ≤ t.size := by
  have sep : Disjoint (lows f) (highs f) := by
    apply disjoint_left.mpr
    intro z h k
    simp only [lows,highs,mem_filter,mem_univ,true_and] at h k
    exact k.1 h.1
  rw [← card_union_of_disjoint sep]
  have bound : (lows f ∪ highs f).card ≤ (range t.size).card := by
    apply card_le_card_of_injOn t.index (fun a _ => mem_range.mpr (t.bounded a))
    intro a ha b hb he
    have good (z) (m : z ∈ lows f ∪ highs f) : First f z ∨ Last f z := by
      simpa [lows,highs] using m
    exact distinct exactly (good a ha) (good b hb) he
  simpa using bound

end Tree
end Direct.Ordered
