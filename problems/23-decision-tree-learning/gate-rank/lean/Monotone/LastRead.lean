import Monotone.Rank
import Mathlib.Data.Finset.Card

/-! For a conjunction, even on odd support, a single-zero word
survives pruning to paths that read the entire support. -/
namespace CubeTree.LastRead
open Finset Tree
variable {I : Type} [DecidableEq I]

def path (x : I → Bool) : Tree I → Finset I
| .leaf _ => ∅
| .ask i a b => insert i (if x i then path x b else path x a)

def flip (x : I → Bool) (j : I) : I → Bool := fun i => if i = j then !x i else x i

theorem stable (t : Tree I) (x : I → Bool) (j : I) (miss : j ∉ path x t) :
    t.eval (flip x j) = t.eval x := by
  induction t with
  | leaf => rfl
  | ask i l r hl hr =>
    rw [path] at miss
    have diff : i ≠ j := by rintro rfl; exact miss (mem_insert_self _ _)
    have fixed : flip x j i = x i := by simp [flip,diff]
    rw [eval,eval,fixed]
    cases xi : x i
    · exact hl (fun h => miss (mem_insert_of_mem (by simpa [xi] using h)))
    · exact hr (fun h => miss (mem_insert_of_mem (by simpa [xi] using h)))

/-- Flip the last first visit of the required set. No assumption on
repeated tests or on the order of the unrelated probes is needed. -/
theorem last (t : Tree I) (x : I → Bool) (S : Finset I)
    (ne : S.Nonempty) (all : S ⊆ path x t) :
    ∃ j ∈ S, S ⊆ path (flip x j) t := by
  induction t generalizing S with
  | leaf z =>
    obtain ⟨i,hi⟩ := ne
    have bad := all hi
    simp [path] at bad
  | ask i l r hl hr =>
    rw [path] at all
    by_cases rem : (S.erase i).Nonempty
    · have sub : S.erase i ⊆ (if x i then path x r else path x l) := by
        intro j hj
        exact (mem_insert.mp (all (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      have aux : ∃ j ∈ S.erase i, S.erase i ⊆
          (if x i then path (flip x j) r else path (flip x j) l) := by
        cases hx : x i
        · rw [hx] at sub
          exact hl _ rem sub
        · rw [hx] at sub
          exact hr _ rem sub
      obtain ⟨j,hj,h⟩ := aux
      have eq : flip x j i = x i := by simp [flip,(mem_erase.mp hj).1.symm]
      refine ⟨j,(mem_erase.mp hj).2,?_⟩
      rw [path,eq]
      intro k hk
      by_cases same : k = i
      · exact mem_insert.mpr (.inl same)
      · exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨same,hk⟩)))
    · have single (j : I) (hj : j ∈ S) : j = i := by
        by_contra no
        exact rem ⟨j,mem_erase.mpr ⟨no,hj⟩⟩
      obtain ⟨j,hj⟩ := ne
      refine ⟨j,hj,?_⟩
      rw [path]
      exact fun _ hk => mem_insert.mpr (.inl (single _ hk))

def ones (_ : I) := true

theorem conjunction (t : Tree I) (S : Finset I) (ne : S.Nonempty)
    (full : t.eval ones = true)
    (miss : ∀ i ∈ S, t.eval (flip ones i) = false) :
    ∃ j ∈ S, S ⊆ path (flip ones j) t ∧ t.eval (flip ones j) = false := by
  have all : S ⊆ path ones t := by
    intro i hi
    by_contra absent
    have e := stable t ones i absent
    rw [full,miss i hi] at e
    contradiction
  obtain ⟨j,hj,h⟩ := last t ones S ne all
  exact ⟨j,hj,h,miss j hj⟩

end CubeTree.LastRead
