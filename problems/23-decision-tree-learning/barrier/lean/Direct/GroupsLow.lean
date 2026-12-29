import Direct.GroupsHigh

/-! A row with a fixed zero becomes an independent OR. -/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {R J : Type}

def rest (i : R) (x : Finset (Cell R J)) : Prop :=
  (∀ k, k ≠ i → ∃ j, (some k, j) ∈ x) ∧
    ∃ a : Option R, a ≠ some i ∧ ∀ j, (a,j) ∈ x

def damaged (i : R) (j : J) (x : Finset (Cell R J)) : Prop :=
  ∃ l, l ≠ j ∧ (some i,l) ∈ x

theorem row_split (i : R) (j : J) (x : Finset (Cell R J)) :
    pin rule (some i,j) false x ↔ damaged i j x ∧ rest i x := by
  rw [pin_neg]
  constructor
  · rintro ⟨hit, a, full⟩
    obtain ⟨l,hl⟩ := hit i
    obtain ⟨e,m⟩ := mem_erase.mp hl
    refine ⟨⟨l, fun q => e (q ▸ rfl), m⟩, ?_, a, ?_, ?_⟩
    · intro k _
      obtain ⟨v, hv⟩ := hit k
      exact ⟨v, mem_of_mem_erase hv⟩
    · rintro rfl
      exact (mem_erase.mp (full j)).1 rfl
    · exact fun v => mem_of_mem_erase (full v)
  · rintro ⟨⟨l,ne,m⟩, hit, a, ai, full⟩
    refine ⟨?_, a, fun z => mem_erase.mpr ⟨fun e => ai (congrArg Prod.fst e), full z⟩⟩
    intro k
    by_cases e : k = i
    · subst k
      exact ⟨l, mem_erase.mpr ⟨fun q => ne (congrArg Prod.snd q), m⟩⟩
    obtain ⟨v,hv⟩ := hit k e
    exact ⟨v, mem_erase.mpr ⟨fun q => e (Option.some.inj (congrArg Prod.fst q)), hv⟩⟩

variable [Fintype R] [Fintype J] {r : ℕ}

theorem row_low (i : R) (j : J) (one : 1 ≤ r)
    (cost : Fintype.card R - 1 + Fintype.card J ≤ r) :
    Product r (pin rule (some i,j) false) := by
  apply two (L := fun p => p.1 = some i) (row_split i j)
  · rintro x ⟨l, ne, m⟩
    refine ⟨{(some i,l)}, singleton_subset_iff.mpr m, ?_, by simp, ?_⟩
    · simpa using one
    · exact fun y hy => ⟨l, ne, singleton_subset_iff.mp hy⟩
  · rintro x ⟨hits, a, ai, full⟩
    obtain ⟨t, tx, size, meet, inside⟩ :=
      selection (s := univ.erase i) (x := x)
        (fun k h => hits k (mem_erase.mp h).1)
    rw [card_erase_of_mem (mem_univ _), card_univ] at size
    refine ⟨t ∪ allOf a, union_subset tx ?_, ?_, ?_, ?_⟩
    · rintro ⟨b,l⟩ h
      obtain rfl := mem_allOf.mp h
      exact full _
    · have z := card_union_le t (allOf a)
      rw [size_allOf] at z
      omega
    · intro p hp
      rcases mem_union.mp hp with u | u
      · obtain ⟨k, ki, e⟩ := inside p u
        rw [e]
        exact fun q => (mem_erase.mp ki).1 (Option.some.inj q)
      · obtain ⟨b,l⟩ := p
        obtain rfl := mem_allOf.mp u
        exact ai
    · intro y sub
      refine ⟨?_, a, ai, fun v => sub (mem_union_right _ (by simp))⟩
      intro k ne
      obtain ⟨l,kl⟩ := meet k (by simp [ne])
      exact ⟨l, sub (mem_union_left _ kl)⟩

end Direct.Groups
