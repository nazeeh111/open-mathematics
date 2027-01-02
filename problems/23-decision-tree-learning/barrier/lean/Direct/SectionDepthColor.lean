import Direct.SectionDepthBlocks

/-!
# Combining individual settings on disjoint supports

Greedily color the intersection graph. Within each color no two
prescribed settings constrain the same position.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Section.Depth

variable {I X C : Type} {B : I → Finset X} {G : I → Input X → Bool} {Δ : ℕ}

/-- The other slots with at least one common position. -/
def neighbors [DecidableEq I] [Fintype I] (B : I → Finset X) (i : I) : Finset I :=
  univ.filter fun j => j ≠ i ∧ ∃ p ∈ B i, p ∈ B j

theorem color_sets [DecidableEq I] [Fintype I] (degree : ∀ i, (neighbors B i).card ≤ Δ) :
    ∃ col : I → Fin (Δ+1), ∀ i j, col i = col j → i ≠ j → Disjoint (B i) (B j) := by
  have partials (S : Finset I) : ∃ col : I → Fin (Δ+1),
      ∀ i ∈ S, ∀ j ∈ S, col i = col j → i ≠ j → Disjoint (B i) (B j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨col,ok⟩ := ih
      have room : ((neighbors B i).image col).card < (univ : Finset (Fin (Δ+1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans (degree i))
      obtain ⟨c,_,free⟩ := exists_mem_not_mem_of_card_lt_card room
      have safe (j : I) (ne : j ≠ i) (eq : col j = c) : Disjoint (B i) (B j) := by
        by_contra clash
        have m : j ∈ neighbors B i :=
          mem_filter.mpr ⟨mem_univ _, ne, not_disjoint_iff.mp clash⟩
        exact free (mem_image.mpr ⟨j,m,eq⟩)
      refine ⟨Function.update col i c, ?_⟩
      intro j hj k hk eq ne
      by_cases left : j = i
      · subst j
        exact safe k ne.symm (by simpa [ne.symm] using eq.symm)
      by_cases right : k = i
      · subst k
        exact (safe j ne (by simpa [ne] using eq)).symm
      exact ok j (mem_of_mem_insert_of_ne hj left) k (mem_of_mem_insert_of_ne hk right)
        (by simpa [left,right] using eq) ne
  obtain ⟨col,ok⟩ := partials univ
  exact ⟨col,fun i j => ok i (mem_univ _) j (mem_univ _)⟩

theorem common_per_color (support : Supported B G) {col : I → C}
    (apart : ∀ i j, col i = col j → i ≠ j → Disjoint (B i) (B j))
    (a : I → Input X) :
    ∃ base : C → Input X, ∀ i, residual B G (base (col i)) i = residual B G (a i) i := by
  have pick (c : C) (p : X) : ∃ v : Bool, ∀ i, col i = c → p ∈ B i → v = a i p := by
    by_cases h : ∃ j, col j = c ∧ p ∈ B j
    · obtain ⟨j,eq,hj⟩ := h
      refine ⟨a j p,fun i hi hp => ?_⟩
      by_cases e : j = i
      · rw [e]
      exact (disjoint_left.mp (apart j i (eq.trans hi.symm) e) hj hp).elim
    exact ⟨false,fun i hi hp => (h ⟨i,hi,hp⟩).elim⟩
  choose base consistent using pick
  refine ⟨base,fun i => ?_⟩
  funext x
  apply support i
  intro p hp
  rw [consistent (col i) p i rfl hp]

end Direct.Section.Depth
