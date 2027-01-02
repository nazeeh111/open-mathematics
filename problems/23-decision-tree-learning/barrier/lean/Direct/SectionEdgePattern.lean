import Direct.SectionEdgeExpose

/-!
# A small prescription suffices

Two flags for the target and three bits for each neighbor suffice. No
restriction is imposed on any bit of any position outside these groups.
The resulting subcube is chosen before examining the sweep's replies.
-/

open Finset UniformBarrier
namespace Direct.Section.Edge
open Splice Skip

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    {B : J → Finset I} {G : J → Event I} {j : J} {b Δ : ℕ}

def strength (b Δ : ℕ) := (3 * Δ + 2) * b

noncomputable def positions (B : J → Finset I) (j : J) : Finset (I × Fin 3) :=
  (B j ×ˢ {0, 2}) ∪ ((neighbors B j).biUnion B ×ˢ univ)

theorem positions_bound (width : ∀ k, (B k).card ≤ b) (few : (neighbors B j).card ≤ Δ) :
    (positions B j).card ≤ strength b Δ := by
  have bound : ((neighbors B j).biUnion B).card ≤ Δ * b := by
    refine card_biUnion_le.trans ((sum_le_sum (fun k _ => width k)).trans ?_)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_right _ few
  unfold positions
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, card_univ, Fintype.card_fin,
    show ({0, 2} : Finset (Fin 3)).card = 2 by decide]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (width j)) (Nat.mul_le_mul_right _ bound)).trans
    (by unfold strength; exact le_of_eq (by ring))

/-- A single consistent choice of the prescribed bits works. Overlaps of
two neighbors cannot conflict since a private position has one owner. -/
theorem prescription (B : J → Finset I) (G : J → Event I) (j : J) (x : Input I) :
    ∃ w : Tape I, ∀ z, Agrees (positions B j) z w → Follows B G j x z := by
  classical
  let A := (neighbors B j).biUnion (owned B)
  let p := (neighbors B j).filter fun k => G k x = true
  let w : Tape I := fun u => if u.2 = 1 then command B p u.1 else decide (u.1 ∈ A)
  have only (k : J) (i : I) (mem : i ∈ B k) (a : i ∈ A) :
      k ∈ neighbors B j ∧ Depth.exclusive B k i := by
    obtain ⟨l, near, hl⟩ := mem_biUnion.mp a
    have ex := mem_owned.mp hl
    rw [ex.2 k mem]
    exact ⟨near, ex⟩
  have off (i : I) (mem : i ∈ B j) : i ∉ A :=
    fun a => not_neighbor B j (only j i mem a).1
  refine ⟨w, ?_⟩
  intro z agree
  have localBit (k : J) (near : k ∈ neighbors B j) (i : I) (mem : i ∈ B k) (r : Fin 3) :
      z (i, r) = w (i, r) :=
    agree _ (mem_union_right _ (mem_product.mpr ⟨mem_biUnion.mpr ⟨k, near, mem⟩, mem_univ _⟩))
  constructor
  · intro i mem
    rw [agree (i, 0) (mem_union_left _ (mem_product.mpr ⟨mem, by simp⟩))]
    simp [w, off i mem]
  · intro i mem
    rw [agree (i, 2) (mem_union_left _ (mem_product.mpr ⟨mem, by simp⟩))]
    simp [w, off i mem]
  · intro k near i mem shared
    rw [localBit k near i mem]
    have out : i ∉ A := fun a => shared (only k i mem a).2
    simp [w, out]
  intro k near i ex
  have a : i ∈ A := mem_biUnion.mpr ⟨k, near, mem_owned.mpr ex⟩
  simp [localBit k near i ex.1, w, a, command_eq p ex, p, near]

end Direct.Section.Edge
