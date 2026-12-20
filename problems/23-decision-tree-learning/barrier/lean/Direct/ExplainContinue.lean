import Direct.ExplainRound

/-! Every successful difference decreases the potential and preserves liveness. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K]
  {p : Finset I → Finset J → K} {S : Finset I} {Z : Finset J}
  {a : Depth I} {d : ℕ} {F G : Finset I → ℚ}

omit [Fintype I] in
theorem Move_ext (v : Move p S Z) : live p (insert v.i S) := detected v.hit

theorem Move_lt (v : Move p S Z) : left p (insert v.i S) < left p S :=
  left_lt ⟨subset_insert _ _,fun h => v.fresh (h (mem_insert_self _ _))⟩ (Move_ext v)

def remain (p : Finset I → Finset J → K) (S : Finset I) : ℚ := left p S

theorem Move_dec (v : Move p S Z) :
    remain p (insert v.i S) ≤ remain p S - 1 := by
  rw [le_sub_iff_add_le,remain,remain]
  exact_mod_cast (show left p (insert v.i S) + 1 ≤ left p S from Move_lt v)

/-- Comparison of continuations is necessary only on reachable sets. -/
theorem retain_mono (a : Depth I) (Z : Finset J)
    (le : ∀ U, live p U → F U ≤ G U) (ok : live p S) (k : ℕ) (X : Finset I) :
    retain a p Z F k S X ≤ retain a p Z G k S X := by
  induction k generalizing S X with
  | zero => exact le _ ok
  | succ k ih =>
    rw [retain,retain]
    apply mean_mono
    intro Y
    split_ifs with e
    · exact le _ ok
    exact ih (Move_ext (pick a p S Z X Y e)) _

theorem retain_scale (a : Depth I) (p : Finset I → Finset J → K)
    (Z : Finset J) (c : ℚ) (F : Finset I → ℚ) (k : ℕ) (S X : Finset I) :
    retain a p Z (fun U => c * F U) k S X = c * retain a p Z F k S X := by
  induction k generalizing S X with
  | zero => rfl
  | succ k ih =>
    rw [retain,retain,← mean_scale]
    congr 1
    funext Y
    split_ifs
    · rfl
    exact ih _ _

variable [Fintype J]

theorem round_mono (a : Depth I) (d : ℕ)
    (le : ∀ U, live p U → F U ≤ G U) (ok : live p S) :
    round a p F d S ≤ round a p G d S := by
  refine mean_mono fun Z => mean_mono fun Y => mean_mono fun X => ?_
  unfold pair
  split_ifs with e
  · exact le _ ok
  exact retain_mono a Z le (Move_ext (pick a p S Z X Y e)) _ _

theorem round_scale (a : Depth I) (p : Finset I → Finset J → K)
    (c : ℚ) (F : Finset I → ℚ) (d : ℕ) (S : Finset I) :
    round a p (fun U => c * F U) d S = c * round a p F d S := by
  have pair_eq (Z : Finset J) (X Y : Finset I) :
      pair a p Z (fun U => c * F U) d S X Y = c * pair a p Z F d S X Y := by
    unfold pair
    split_ifs
    · rfl
    exact retain_scale _ _ _ _ _ _ _ _
  simp only [round,slice,pair_eq,mean_scale]

end Walk

end Direct.Explain
