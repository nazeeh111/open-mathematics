import Direct.GroupsFace
import Mathlib.Data.Finset.Max

/-!
Branch on free names of a failing restriction. Mathematically we may
choose a smallest such set. This file does not bound its dimension or
formalize the efficient method for finding a small one.
-/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I : Type} [Fintype I] {r : ℕ} {f : Finset I → Prop} {a c : Finset I}

def candidates (r : ℕ) (f : Finset I → Prop) (a : Finset I) :=
  (univ : Finset I).powerset.filter fun t => a ⊆ t ∧ ¬ Controls r f t

theorem candidate_available (no : ¬ Controls r f a) : (candidates r f a).Nonempty :=
  ⟨a, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Subset.refl _, no⟩⟩

def closedSet (no : ¬ Controls r f a) : Finset I :=
  Classical.choose (exists_max_image (candidates r f a) card (candidate_available no))

theorem closed_bad (no : ¬ Controls r f a) :
    a ⊆ closedSet no ∧ ¬ Controls r f (closedSet no) := by
  exact (mem_filter.mp (Classical.choose_spec
    (exists_max_image (candidates r f a) card (candidate_available no))).1).2

def nextTests (no : ¬ Controls r f a) : Finset I :=
  univ \ closedSet no

theorem next_small (no : ¬ Controls r f a) (h : a ⊆ c) (m : ¬ Controls r f c) :
    (nextTests no).card ≤ (univ \ c).card := by
  have hc : c ∈ candidates r f a :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h, m⟩
  have le : c.card ≤ (closedSet no).card := (Classical.choose_spec
    (exists_max_image (candidates r f a) card (candidate_available no))).2 c hc
  rw [nextTests, card_sdiff (subset_univ _), card_sdiff (subset_univ _)]
  exact Nat.sub_le_sub_left le _

theorem next_hits (no : ¬ Controls r f a) (h : Controls r f c) :
    ∃ i ∈ nextTests no, i ∈ c := by
  have bad := (closed_bad no).2
  unfold Controls at bad
  obtain ⟨z, hz⟩ := not_forall.mp bad
  obtain ⟨i, ic, free⟩ := meets_failure h hz
  exact ⟨i, mem_sdiff.mpr ⟨mem_univ _, free⟩, ic⟩

theorem next_fresh (no : ¬ Controls r f a) {i : I} (hi : i ∈ nextTests no) :
    i ∉ a := fun m => (mem_sdiff.mp hi).2 ((closed_bad no).1 m)

end Direct.Groups
