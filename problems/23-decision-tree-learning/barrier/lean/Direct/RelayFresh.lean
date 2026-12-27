import Direct.RelayWords

/-! Correctness of verified deletion and local cutoff accounting. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S D : Finset I}
  {F : (I → Bool) → Bool} {x : I → Bool}

/-- Forgetting a real assignment is local to the continuation. In the
calling context, a selector verifies equality on the current subcube. -/
def wipe (D : Finset I) (x : I → Bool) : I → Bool :=
  fun i => if i ∈ D then false else x i

theorem wiped (h : depends F S) (free : Disjoint S D) :
    F (wipe D x) = F x := by
  exact h _ _ (fun i m => if_neg (disjoint_left.mp free m))

theorem next_delete (D E : Finset I) (x : I → Bool) :
    wipe D (wipe E x) = wipe (D ∪ E) x := by
  funext i
  by_cases m : i ∈ D <;> simp [wipe,m]

theorem overwrite (D E : Finset I) (h : E ⊆ D) (x : I → Bool) :
    wipe D (wipe E x) = wipe D x := by rw [next_delete,union_eq_left.mpr h]

theorem preserved {E C : Finset I} (inc : E ⊆ D)
    (old : F x = F (wipe E x))
    (same : ∀ y, (∀ i ∈ C, x i = y i) →
      F (wipe E x) = F (wipe E y))
    (safe : Disjoint C (D \ E)) : F x = F (wipe D x) := by
  rw [old]
  have e := same (wipe (D \ E) x) (fun i m =>
    (if_neg (show i ∉ D \ E from disjoint_left.mp safe m)).symm)
  rw [next_delete,union_sdiff_of_subset inc] at e
  exact e

/-- A full segment certifies the global stopping depth even if some
of its answers were replayed from earlier segments. -/
theorem horizon {l : List I} {asked : Finset I} {d : ℕ}
    (fresh : l.Nodup) (inside : ∀ i ∈ l, i ∈ asked)
    (limit : d ≤ l.length) : d ≤ asked.card := by
  rw [← List.toFinset_card_of_nodup fresh] at limit
  exact limit.trans (card_le_card (fun i m => inside i (List.mem_toFinset.mp m)))

end Direct.Relay
