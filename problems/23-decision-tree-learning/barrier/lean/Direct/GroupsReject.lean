import Direct.GroupsBoard

/-!
A positive prime that no product can split across factors. Each of its
core entries can be linked to every selected row entry by a no word.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {R J A : Type} [Fintype R] [Fintype J] {r : ℕ}

theorem standards_win (j : J) : rule (standards j (R := R)) := by
  exact ⟨fun i => ⟨j, (row_mem j j i).mpr rfl⟩, none, core_mem j⟩

theorem standards_need (j l : J) (ne : j ≠ l) (a : Cell R J)
    (ha : a ∈ standards j) : ¬rule ((standards j).erase a) := by
  rcases a with ⟨_|i,t⟩
  · rintro ⟨_, b, full⟩
    cases b with
    | none => exact (mem_erase.mp (full t)).1 rfl
    | some i => exact ne ((row_mem j l i).mp (mem_of_mem_erase (full l)))
  · obtain rfl := (row_mem j t i).mp ha
    rintro ⟨part, _⟩
    obtain ⟨k,hk⟩ := part i
    have e := (row_mem _ _ _).mp (mem_of_mem_erase hk)
    exact (mem_erase.mp hk).1 (Prod.ext rfl e.symm)

def missing (u j : J) : Finset (Cell R J) :=
  univ.filter fun p => p.2 ≠ if p.1 = none then u else j

theorem missing_no (u j : J) : ¬rule (missing u j (R := R)) := by
  rintro ⟨_, a, full⟩
  cases a with
  | none => have bad := full u; simp [missing] at bad
  | some i => have bad := full j; simp [missing] at bad

theorem missing_win (u j l : J) (ne : j ≠ l) (a : Option R) :
    rule (insert (a, if a = none then u else j) (missing u j (R := R))) := by
  refine ⟨fun row => ⟨l, mem_insert_of_mem ?_⟩, a, ?_⟩
  · simp [missing, ne.symm]
  · intro k
    by_cases q : k = if a = none then u else j
    · simp [q]
    · exact mem_insert_of_mem (by simpa [missing] using q)

theorem rule_not_product (i₀ : R) (j l : J) (ne : j ≠ l)
    (t : r < Fintype.card J + Fintype.card R) :
    ¬Product r (rule (R := R) (J := J)) := by
  rintro ⟨A, _, own, g, h⟩
  have link (u : J) (i : R) : own (none,u) = own (some i,j) := by
    apply h.link (missing_no u j)
    · simpa using missing_win u j l ne (none : Option R)
    · simpa using missing_win u j l ne (some i)
  have join : ∀ p ∈ standards j, own p = own (some i₀,j) := by
    rintro ⟨_|i,u⟩ hp
    · exact link u i₀
    · obtain rfl := (row_mem j u i).mp hp
      exact (link j i).symm.trans (link j i₀)
  have z := h.count (standards_win j) (standards_need j l ne)
    _ (Subset.refl _) _ join
  rw [standards_size] at z
  exact (Nat.not_lt.mpr z) t

end Direct.Groups
