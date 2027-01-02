import Direct.SectionDepthRank
import Direct.SectionDepthTail

/-!
# From the minimum leaf count to rank

For a tree of rank at most `r` and depth at most `b`, the leaf count is
bounded by the sum of the first `r+1` binomial coefficients of order `b`.
To use this with a padded gate, fix every unused coordinate and remove
repeated questions. This can only decrease the Strahler number.
-/

open Finset UniformBarrier
namespace Direct.Section.Depth
open Repetition.Cut

variable {X I : Type} {b r d u : ℕ}

theorem leaves_binomial {t : DT X} (short : depth t ≤ b) (low : strahler t ≤ r) :
    t.leaves ≤ capacity b r := by
  induction t generalizing b r with
  | leaf => exact capacity_pos _ _
  | ask p l h il ih =>
    rw [depth] at short
    rw [strahler_ask] at low
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨sl,sh⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ short)
      cases r with
      | zero => split at low <;> omega
      | succ r =>
        have alt : (strahler l ≤ r ∧ strahler h ≤ r+1) ∨
            (strahler h ≤ r ∧ strahler l ≤ r+1) := by
          split at low <;> omega
        rw [Tree.leaves, capacity_step]
        rcases alt with hl|hh
        · exact Nat.add_le_add (il sl hl.1) (ih sh hl.2)
        · rw [Nat.add_comm l.leaves]
          exact Nat.add_le_add (ih sh hh.1) (il sl hh.2)

theorem prune_rank [DecidableEq X] (t : DT X) (A : Face X) :
    strahler (prune t A) ≤ strahler t := by
  induction t generalizing A with
  | leaf => exact le_rfl
  | ask p l h il ih =>
    rw [prune]
    cases A p with
    | none => exact Budget.combine_mono (il _) (ih _)
    | some v =>
      have sides := Budget.sides (strahler l) (strahler h)
      cases v
      · exact (il A).trans sides.1
      · exact (ih A).trans sides.2.1

private theorem fresh_depth [DecidableEq X] {t : DT X} {A : Face X} {S : Finset X}
    (fr : Fresh t A) (free : ∀ i, A i = none → i ∈ S) : depth t ≤ S.card := by
  induction t generalizing A S with
  | leaf => exact Nat.zero_le _
  | ask p l h il ih =>
    rw [Fresh] at fr
    have miss (v : Bool) (i : X) (e : pin A p v i = none) : i ∈ S.erase p := by
      by_cases eq : i = p
      · subst i
        simp [pin] at e
      exact mem_erase.mpr ⟨eq, free i (by simpa [pin,eq] using e)⟩
    rw [depth, ← card_erase_add_one (free p fr.1)]
    exact Nat.succ_le_succ (max_le (il fr.2.1 (miss false)) (ih fr.2.2 (miss true)))

/-- The lower bound on the *minimum* number of leaves is the only
hardness premise. It ranges over all trees on the original input type. -/
theorem rank_of_leaves {S : Finset X} {f : Input X → Bool}
    (support : ∀ x y, (∀ p ∈ S, x p = y p) → f x = f y)
    (width : S.card ≤ b)
    (hard : ∀ t : DT X, t.run = f → capacity b r < t.leaves) :
    RankAtLeast f (r+1) := by
  classical
  intro t computes
  by_contra! low
  let A : Face X := fun p => if p ∈ S then none else some false
  have eq : (prune t A).run = f := by
    rw [Repetition.Prune.run_prune, computes]
    funext x
    apply support
    intro p hp
    simp [Repetition.Prune.write, A, hp]
  have short : depth (prune t A) ≤ S.card :=
    fresh_depth (prune_fresh t A) (by simp [A])
  exact Nat.not_le.mpr (hard _ eq)
    (leaves_binomial (short.trans width) ((prune_rank _ _).trans (by omega)))

/-- A fixed positive exponential rate for the minimum leaf count gives a
linear rank floor. For a given `d` one may take `u = ⌈log₂(4d)⌉`. -/
theorem rank_of_rate {S : Finset X} {f : Input X → Bool}
    (support : ∀ x y, (∀ p ∈ S, x p = y p) → f x = f y)
    (width : S.card ≤ b) (scale : 4*d ≤ 2^u) (small : u*r*(2*d) < b)
    (hard : ∀ t : DT X, t.run = f → 2^b ≤ t.leaves^d) :
    RankAtLeast f (r+1) := by
  refine rank_of_leaves support width fun t eq => ?_
  by_contra! le
  exact Nat.not_le.mpr (capacity_rate scale small) ((hard t eq).trans (Nat.pow_le_pow_left le d))

theorem residual_support (B : I → Finset X) (G : I → Input X → Bool) (base : Input X) :
    Supported B (residual B G base) := by
  intro i x y same
  apply congrArg (G i)
  funext p
  by_cases e : exclusive B i p
  · simp [e, same p e.1]
  · simp [e]

end Direct.Section.Depth
