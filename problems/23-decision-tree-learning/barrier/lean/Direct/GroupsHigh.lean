import Direct.GroupsCover

/-! Fixing a core position, or fixing any one position high. -/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I : Type}

theorem pin_pos {f : Finset I → Prop} (i : I) (x : Finset I) [DecidableEq I] :
    pin f i true x ↔ f (insert i x) := by
  unfold pin setBit
  simp only [if_true]
  apply iff_of_eq
  congr 4
  exact Subsingleton.elim _ _

theorem pin_neg {f : Finset I → Prop} (i : I) (x : Finset I) [DecidableEq I] :
    pin f i false x ↔ f (x.erase i) := by
  unfold pin setBit
  simp only [Bool.false_eq_true, if_false]
  apply iff_of_eq
  congr 4
  exact Subsingleton.elim _ _

variable {R J : Type} [Fintype R] [Fintype J] {r : ℕ}

theorem core_low (j : J)
    (cost : Fintype.card R - 1 + Fintype.card J ≤ r) :
    Product r (pin rule ((none : Option R),j) false) := by
  apply single
  intro x hx
  rw [pin_neg] at hx
  obtain ⟨hits, a, full⟩ := hx
  cases a with
  | none => exact False.elim ((mem_erase.mp (full j)).1 rfl)
  | some a =>
    obtain ⟨t, sub, size, special, forces⟩ := full_row hits a full
    refine ⟨t, sub.trans (erase_subset _ _), size.trans cost, by simp, ?_⟩
    intro y ty
    rw [pin_neg]
    apply forces
    intro p pt
    exact mem_erase.mpr ⟨fun e => special p pt (congrArg Prod.fst e), ty pt⟩

theorem any_high (v : Cell R J) (cost : Fintype.card R + Fintype.card J ≤ r+1) :
    Product r (pin rule v true) := by
  apply single
  intro x hx
  rw [pin_pos] at hx
  suffices ∃ t : Finset (Cell R J), t ⊆ insert v x ∧ t.card ≤ r+1 ∧
      (v ∈ t ∨ t.card ≤ r) ∧ ∀ y, t ⊆ y → rule y by
    obtain ⟨t, sub, size, test, forces⟩ := this
    refine ⟨t.erase v, ?_, ?_, by simp, ?_⟩
    · intro p hp
      exact (mem_insert.mp (sub (mem_of_mem_erase hp))).resolve_left (mem_erase.mp hp).1
    · rcases test with hit | short
      · rw [card_erase_of_mem hit]
        omega
      · exact (card_le_card (erase_subset _ _)).trans short
    · intro y ty
      rw [pin_pos]
      apply forces
      intro p hp
      by_cases same : p = v
      · exact mem_insert.mpr (Or.inl same)
      · exact mem_insert_of_mem (ty (mem_erase.mpr ⟨same, hp⟩))
  obtain ⟨hits, a, full⟩ := hx
  cases a with
  | some i =>
    obtain ⟨t, sub, size, _, forces⟩ := full_row hits i full
    have pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨i⟩
    exact ⟨t, sub, by omega, Or.inr (by omega), forces⟩
  | none =>
    let s := (univ : Finset R).filter fun i => v.1 ≠ some i
    obtain ⟨t, sub, size, meet, _⟩ :=
      selection (s := s) (x := insert v x) (fun i _ => hits i)
    let u : Finset (Cell R J) := insert v (allOf none ∪ t)
    refine ⟨u, ?_, ?_, Or.inl (mem_insert_self _ _), ?_⟩
    · apply insert_subset (mem_insert_self _ _)
      refine union_subset ?_ sub
      rintro ⟨b,j⟩ h
      obtain rfl := mem_allOf.mp h
      exact full _
    · have z := card_union_le (allOf none (R := R) (J := J)) t
      rw [size_allOf] at z
      by_cases c : v.1 = none
      · have vv : v ∈ allOf (none : Option R) := by
          exact (mem_allOf (a := none) (b := v.1) (j := v.2)).mpr c.symm
        have le := card_le_univ s
        dsimp [u]
        rw [insert_eq_of_mem (mem_union_left _ vv)]
        omega
      · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp c
        have ss : s = (univ.erase i : Finset R) := by
          ext j
          simp [s, hi, ne_comm]
        rw [ss, card_erase_of_mem (mem_univ _), card_univ] at size
        have pos := Fintype.card_pos_iff.mpr (Nonempty.intro i)
        have ins : u.card ≤ (allOf none ∪ t).card + 1 := card_insert_le _ _
        omega
    · intro y uy
      refine ⟨?_, none, ?_⟩
      · intro i
        by_cases c : v.1 = some i
        · refine ⟨v.2, uy ?_⟩
          rw [← c, Prod.mk.eta]
          exact mem_insert_self _ _
        obtain ⟨j,ij⟩ := meet i (by simp [s, c])
        exact ⟨j, uy (mem_insert_of_mem (mem_union_right _ ij))⟩
      · intro j
        exact uy (mem_insert_of_mem (mem_union_left _ (by simp)))

end Direct.Groups
