import Direct.ExplainDifference

/-! Bisection finds a new bit and a retained point. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [DecidableEq I] [Field K]
  {p : Finset I → Finset J → K} {S : Finset I}

/-- An extension with a concrete nonzero derivative value. -/
structure Move (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J) where
  i : I
  x : Finset I
  fresh : i ∉ S
  hit : diff p (insert i S) Z x ≠ 0

/-- A binary search among the coordinates on which X and Y may differ.
There are at most h fresh midpoint evaluations on any path. The recursive
definition depends on the two endpoint values and that midpoint. -/
def bisect (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J)
    (h : ℕ) (B X Y : Finset I)
    (cap : B.card ≤ 2^h) (away : ∀ i ∉ B, (i ∈ X ↔ i ∈ Y))
    (differs : diff p S Z X ≠ diff p S Z Y) : Move p S Z := by
  induction h generalizing B X Y with
  | zero =>
    have ne : X ≠ Y := fun eq => differs (by rw [eq])
    have ex : ∃ i, ¬(i ∈ X ↔ i ∈ Y) := by
      by_contra! hn
      exact ne (Finset.ext hn)
    let i := Classical.choose ex
    have ini : i ∈ B := Classical.byContradiction fun hi =>
      Classical.choose_spec ex (away _ hi)
    have off (j : I) (hj : j ≠ i) : j ∈ X ↔ j ∈ Y := by
      apply away
      intro here
      exact hj (card_le_one.mp (by simpa using cap : B.card ≤ 1) j here i ini)
    let A := X.erase i
    have no : i ∉ A := not_mem_erase _ _
    have eq : (X = insert i A ∧ Y = A) ∨ (X = A ∧ Y = insert i A) := by
      have conflict : ¬(i ∈ X ↔ i ∈ Y) := Classical.choose_spec ex
      by_cases hx : i ∈ X
      · have hy : i ∉ Y := fun p => conflict (iff_of_true hx p)
        left
        refine ⟨(insert_erase hx).symm,?_⟩
        ext j
        by_cases e : j = i
        · simp [e,A,hy]
        simp [A,e,off j e]
      have hy : i ∈ Y := Classical.byContradiction fun h => conflict (iff_of_false hx h)
      right
      refine ⟨(erase_eq_of_not_mem hx).symm,?_⟩
      ext j
      by_cases e : j = i
      · simp [e,hy]
      simp [A,e,off j e]
    have nz : diff p S Z (insert i A) ≠ diff p S Z A := by
      rcases eq with ⟨a,b⟩ | ⟨a,b⟩
      · exact fun he => differs (by rw [a,b]; exact he)
      exact fun he => differs (by rw [a,b]; exact he.symm)
    have fresh : i ∉ S := fun hi => nz (diff_in hi A Z)
    exact ⟨i,A,fresh,by rw [diff_next fresh no,sub_ne_zero]; exact nz⟩
  | succ h ih =>
    have has := exists_subset_card_eq (s := B) (min_le_right (2^h) B.card)
    let L := Classical.choose has
    have sub : L ⊆ B := (Classical.choose_spec has).1
    have nL : L.card = min (2^h) B.card := (Classical.choose_spec has).2
    let M := patch L X Y
    by_cases broke : diff p S Z X = diff p S Z M
    · refine ih (B \ L) M Y ?_ ?_ (fun e => differs (broke.trans e))
      · have := card_sdiff_add_card_eq_card sub
        rw [pow_succ] at cap
        omega
      intro j hj
      by_cases inL : j ∈ L
      · exact patch_here inL
      exact (patch_away inL).trans (away j (fun a => hj (mem_sdiff.mpr ⟨a,inL⟩)))
    exact ih L X M (nL.trans_le (min_le_left _ _))
      (fun _ hj => (patch_away hj).symm) broke

end Walk

end Direct.Explain
