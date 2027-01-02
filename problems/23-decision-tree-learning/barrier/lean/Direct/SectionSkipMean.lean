import Direct.RepeatPruneCounts

/-!
# Replacing a whole set of simulated answers

A single random word supplies the replacement values. We average both
over that word and over the input on the actual face. At every step we
charge the influence of the *actual* target on the original face. The
simulated prediction can already have an arbitrary error on this face.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Pivot Repetition.Prune

variable {I : Type} [DecidableEq I] {F : Face I} {S : Finset I} {i : I}

/-- Only the simulated prediction receives the replacement word. -/
def virtualize (S : Finset I) (w : Input I) (T : Input I → Bool) : Input I → Bool :=
  fun x => T (overwrite S x (fun j => w j))

theorem virtualize_insert (hi : i ∉ S) (b : Bool) (w : Input I) (T : Input I → Bool) :
    virtualize (insert i S) (endpoint i b w) T = fixBit (virtualize S w T) i b := by
  funext x
  apply congrArg T
  funext j
  by_cases h : j = i
  · subst j
    simp [overwrite, endpoint, hi]
  by_cases k : j ∈ S <;> simp [overwrite, endpoint, h, k]

variable [Fintype I]

/-- Uniform disagreement on the actual face. -/
def loss (f : Input I → Bool) (F : Face I) (T : Input I → Bool) : ℚ :=
  dist (rest f F) (rest T F)

theorem loss_split (f T : Input I → Bool) (free : F i = none) :
    loss f (pin F i false) T + loss f (pin F i true) T = 2 * loss f F T := by
  simp only [loss, rest_pin _ free, dist_split]

/-- A free simulated bit may be replaced by a fair independent answer
at a cost of half its actual flip influence. -/
theorem pair_loss (f T : Input I → Bool) (free : F i = none) :
    loss f F (fixBit T i false) + loss f F (fixBit T i true) ≤
      2 * loss f F T + influence f F i := by
  have eq (b : Bool) : rest (fixBit T i b) F = fixBit (rest T F) i b := by
    funext x
    simp only [rest, fixBit, write_endpoint free]
  simp only [loss, eq, influence]
  let g := rest f F
  let u := rest T F
  rw [dist_symm (rest f F) (fixBit _ _ false), dist_symm (rest f F) (fixBit _ _ true),
    dist_symm (rest f F) (rest T F)]
  linarith only [dist_triangle (fixBit u i false) (fixBit g i false) g,
    dist_triangle (fixBit u i true) (fixBit g i true) g, dist_split u g i, restore g i]

/-- A uniform replacement on S preserves the coefficient one on the
old error even when the replacement bits will be used repeatedly. -/
theorem mean_loss (f T : Input I → Bool) (free : ∀ i ∈ S, F i = none) :
    avg (fun w => loss f F (virtualize S w T)) ≤
      loss f F T + (∑ i ∈ S, influence f F i) / 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have eq (w : Input I) : virtualize ∅ w T = T := by
      funext x
      apply congrArg T
      funext j
      simp [overwrite]
    simp only [eq, avg_const, sum_empty, zero_div, add_zero, le_refl]
  | @insert i S hi ih =>
    have a := free i (mem_insert_self _ _)
    have h := ih fun j hj => free j (mem_insert_of_mem hj)
    have step : 2 * avg (fun w => loss f F (virtualize (insert i S) w T)) ≤
        2 * avg (fun w => loss f F (virtualize S w T)) + influence f F i := by
      rw [← avg_split _ i, ← avg_add, two_mul, ← avg_add,
        ← avg_const (I := I) (influence f F i), ← avg_add]
      apply avg_mono
      intro w
      rw [virtualize_insert hi, virtualize_insert hi, ← two_mul]
      exact pair_loss f _ a
    rw [sum_insert hi]
    linarith only [step, h]

/-- Fix one word for the whole face, before any real replies are read. -/
theorem fixed_word (f T : Input I → Bool) (free : ∀ i ∈ S, F i = none) :
    ∃ w, loss f F (virtualize S w T) ≤
      loss f F T + (∑ i ∈ S, influence f F i) / 2 := by
  obtain ⟨w, _, minimal⟩ :=
    exists_min_image univ (fun w => loss f F (virtualize S w T)) univ_nonempty
  refine ⟨w, le_trans ?_ (mean_loss f T free)⟩
  rw [← avg_const (I := I) (loss f F (virtualize S w T))]
  exact avg_mono fun y => minimal y (mem_univ _)

theorem low_word (f T : Input I → Bool) {b : ℕ} {θ : ℚ} (rate : 0 ≤ θ)
    (small : S.card ≤ b) (free : ∀ i ∈ S, F i = none)
    (low : ∀ i ∈ S, influence f F i ≤ θ) :
    ∃ w, loss f F (virtualize S w T) ≤ loss f F T + b * θ / 2 := by
  obtain ⟨w, h⟩ := fixed_word f T free
  refine ⟨w, h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ zero_le_two))⟩
  have bound := sum_le_sum low
  rw [sum_const, nsmul_eq_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) rate)

end Direct.Section.Skip
