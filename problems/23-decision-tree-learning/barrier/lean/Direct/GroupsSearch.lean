import Direct.GroupsBranch
import Mathlib.Data.Finset.Union

/-! Soundness and completeness of the common control search. -/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I : Type} [Fintype I] {r : ℕ} {f : Finset I → Prop} {a c : Finset I}

def search (r : ℕ) (f : Finset I → Prop) : ℕ → Finset I → Finset (Finset I)
  | 0, a => if Controls r f a then {a} else ∅
  | fuel + 1, a =>
    if h : Controls r f a then {a}
    else (nextTests h).biUnion fun i => search r f fuel (insert i a)

theorem search_correct {k : ℕ} (result : c ∈ search r f k a) :
    Controls r f c ∧ a ⊆ c ∧ c.card ≤ a.card + k := by
  induction k generalizing a with
  | zero =>
    rw [search] at result
    split at result
    · obtain rfl := mem_singleton.mp result
      exact ⟨by assumption, Subset.refl _, le_rfl⟩
    · simp at result
  | succ k ih =>
    rw [search] at result
    split at result
    · obtain rfl := mem_singleton.mp result
      exact ⟨by assumption, Subset.refl _, Nat.le_add_right _ _⟩
    · obtain ⟨i, _, rec⟩ := mem_biUnion.mp result
      obtain ⟨ok, sub, size⟩ := ih rec
      have ins := card_insert_le i a
      exact ⟨ok, (subset_insert _ _).trans sub, by omega⟩

theorem search_reaches {k : ℕ} (h : Controls r f c) (sub : a ⊆ c)
    (cost : c.card ≤ a.card + k) :
    ∃ b ∈ search r f k a, b ⊆ c := by
  induction k generalizing a with
  | zero =>
    have e : a = c := eq_of_subset_of_card_le sub cost
    subst a
    exact ⟨c, by simp [search, h], Subset.refl _⟩
  | succ k ih =>
    rw [search]
    split
    · exact ⟨a, mem_singleton_self _, sub⟩
    · rename_i no
      obtain ⟨i, hit, ic⟩ := next_hits no h
      have inc := card_insert_of_not_mem (next_fresh no hit)
      obtain ⟨b, rec, bc⟩ := ih (a := insert i a) (insert_subset ic sub) (by omega)
      exact ⟨b, mem_biUnion.mpr ⟨i,hit,rec⟩, bc⟩

theorem found_iff (r k : ℕ) (f : Finset I → Prop) :
    (search r f k ∅).Nonempty ↔ ∃ c : Finset I, c.card ≤ k ∧ Controls r f c := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ok, _, size⟩ := search_correct hc
    exact ⟨c, by simpa using size, ok⟩
  · rintro ⟨c, size, ok⟩
    obtain ⟨b, hb, _⟩ := search_reaches (k := k) ok (empty_subset c) (by simpa using size)
    exact ⟨b,hb⟩

end Direct.Groups
