import Direct.RepeatUnateFaces
import Direct.FitPruneBase
import Direct.RepeatPruneFresh

/-!
# Successive fits on the leaves of a decision tree

Each round supplies the oracle restricted by the answers on the way to
a leaf. The old prediction is replaced by a new tree. A fit supported
on tests with positive influence ignores every coordinate fixed before
the call. This transfers its uniform error bound to the actual face.
-/

open UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I]

/-- Visit each old leaf once. The new tests belong to the next round. -/
def refineOnce (fit : (Input I → Bool) → DT I) (f : Input I → Bool) :
    DT I → Face I → DT I
  | .leaf _, F => prune (fit (rest f F)) F
  | .ask i l r, F =>
      .ask i (refineOnce fit f l (pin F i false)) (refineOnce fit f r (pin F i true))

/-- The starting bit is a placeholder. No oracle calls are needed to choose it. -/
def refineTree (fit : (Input I → Bool) → DT I) (f : Input I → Bool) : ℕ → DT I
  | 0 => .leaf false
  | m + 1 => refineOnce fit f (refineTree fit f m) blank

private theorem prune_depth_le (t : DT I) (F : Face I) : depth (prune t F) ≤ depth t := by
  induction t generalizing F with
  | leaf => exact le_rfl
  | ask i l r il ir =>
    change depth (prune (Tree.ask i l r) F) ≤ max (depth l) (depth r) + 1
    rw [prune]
    cases e : F i with
    | none => exact Nat.succ_le_succ (max_le_max (il _) (ir _))
    | some b =>
      cases b
      · exact Nat.le_succ_of_le ((il _).trans (le_max_left _ _))
      · exact Nat.le_succ_of_le ((ir _).trans (le_max_right _ _))

variable [Fintype I] {f : Input I → Bool} {F G : Face I} {i : I}
  {fit : (Input I → Bool) → DT I} {s h : ℕ} {β α : ℚ}

/-- The two constant predictions partition the mistakes. -/
theorem minority_le_half (f : Input I → Bool) (F : Face I) : minority f F ≤ 1/2 := by
  have total : error f F (.leaf false) + error f F (.leaf true) = 1 := by
    change avg (fun x => disagree (rest f F x) false) +
      avg (fun x => disagree (rest f F x) true) = 1
    have both (c : Bool) : disagree c false + disagree c true = 1 := by
      cases c <;> simp [disagree]
    rw [← avg_add]
    simp only [both, avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (volume_pos I).ne'
  linarith only [minority_le f F false, minority_le f F true, total]

private theorem positive_free (pos : 0 < influence (rest f F) G i) : F i = none := by
  cases e : F i with
  | none => rfl
  | some b =>
    have same : fixBit (rest (rest f F) G) i false = fixBit (rest (rest f F) G) i true := by
      funext x
      apply congrArg f
      funext j
      by_cases h : j = i
      · subst j
        simp [write, e]
      simp [write, Repetition.Pivot.endpoint, h]
    rw [influence, same, dist_self] at pos
    exact (lt_irrefl _ pos).elim

/-- A coordinate pinned by the outer call has zero influence even after
further restrictions. Overwriting the outer pins leaves the fitted tree's
predictions unchanged on the entire cube. -/
theorem rest_of_supported {u : DT I}
    (ok : Supported (fun A j => 0 < influence (rest f F) A j) G u) :
    rest u.run F = u.run := by
  induction u generalizing G with
  | leaf => rfl
  | ask i l r il ir =>
    rw [Supported] at ok
    obtain ⟨pos, left, right⟩ := ok
    have free := positive_free pos
    funext x
    have lo : l.run (write F x) = l.run x := congrFun (il left) x
    have hi : r.run (write F x) = r.run x := congrFun (ir right) x
    have bit : write F x i = x i := by simp [write, free]
    simp only [rest, Tree.run, bit]
    rw [lo, hi]

private theorem error_prune_eq (f : Input I → Bool) (F : Face I) (u : DT I) :
    error f F (prune u F) = error f F u := by
  have same : rest (prune u F).run F = rest u.run F := by
    funext x
    exact prune_run u (write_fits _ _)
  rw [error, same, error]

/-- Apply a uniform fit guarantee to the restricted target. It still has
a representation of at most the original size. -/
theorem fit_on_face (t : DT I) (size : t.leaves ≤ s)
    (step : ∀ v : DT I, v.leaves ≤ s →
      (fit v.run).leaves ≤ s ∧ depth (fit v.run) ≤ h ∧
      Supported (fun G i => 0 < influence v.run G i) blank (fit v.run) ∧
      dist v.run (fit v.run).run ≤ β * minority v.run blank + α) (F : Face I) :
    (fit (rest t.run F)).leaves ≤ s ∧ depth (fit (rest t.run F)) ≤ h ∧
      error t.run F (fit (rest t.run F)) ≤ β * minority t.run F + α := by
  have result := step (prune t F) ((leaves_prune _ _).trans size)
  rw [run_prune] at result
  obtain ⟨small, short, ok, bound⟩ := result
  refine ⟨small, short, ?_⟩
  rw [error, rest_of_supported ok]
  exact bound

/-- Error on a fresh branch averages the two child errors. Thus every
old leaf pays at most β times its previous error plus α, with no factor
depending on the number of leaves. -/
theorem refineOnce_spec (hb : 0 ≤ β)
    (step : ∀ A, (fit (rest f A)).leaves ≤ s ∧ depth (fit (rest f A)) ≤ h ∧
      error f A (fit (rest f A)) ≤ β * minority f A + α)
    (u : DT I) (fr : Fresh u F) :
    Fresh (refineOnce fit f u F) F ∧ depth (refineOnce fit f u F) ≤ depth u + h ∧
    (refineOnce fit f u F).leaves ≤ u.leaves * s ∧
    error f F (refineOnce fit f u F) ≤ β * error f F u + α := by
  induction u generalizing F with
  | leaf b =>
    obtain ⟨small, short, bound⟩ := step F
    rw [refineOnce, depth, zero_add, Tree.leaves, one_mul, error_prune_eq]
    exact ⟨prune_fresh _ _, (prune_depth_le _ _).trans short, (leaves_prune _ _).trans small,
      bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left (minority_le f F b) hb) _)⟩
  | ask i l r il ir =>
    rw [Fresh] at fr
    obtain ⟨free, fl, fr⟩ := fr
    obtain ⟨fl', dl, sl, el⟩ := il fl
    obtain ⟨fr', dr, sr, er⟩ := ir fr
    rw [refineOnce, depth, depth, Tree.leaves, Tree.leaves, add_mul]
    refine ⟨⟨free, fl', fr'⟩, ?_, Nat.add_le_add sl sr, ?_⟩
    · rw [Nat.succ_add]
      exact Nat.succ_le_succ (max_le
        (dl.trans (Nat.add_le_add_right (le_max_left _ _) _))
        (dr.trans (Nat.add_le_add_right (le_max_right _ _) _)))
    · have both := add_le_add el er
      rw [error_ask f free, add_add_add_comm, ← mul_add, error_ask f free l r] at both
      apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 2 from zero_lt_two)
      linarith only [both]

/-- Every positive number of rounds has the relative error bound.
The first call compares to the better constant, regardless of which
placeholder bit was used in the starting tree. -/
theorem refineTree_spec (m : ℕ) (hb : 0 ≤ β) (half : β ≤ 1/2) (ha : 0 ≤ α)
    (step : ∀ A, (fit (rest f A)).leaves ≤ s ∧ depth (fit (rest f A)) ≤ h ∧
      error f A (fit (rest f A)) ≤ β * minority f A + α) :
    Fresh (refineTree fit f m) blank ∧ depth (refineTree fit f m) ≤ m * h ∧
    (refineTree fit f m).leaves ≤ s^m ∧
    (0 < m → dist f (refineTree fit f m).run ≤ β^m * minority f blank + 2 * α) := by
  induction m with
  | zero =>
    rw [refineTree, pow_zero, zero_mul]
    exact ⟨True.intro, le_rfl, le_rfl, fun hm => (Nat.lt_irrefl _ hm).elim⟩
  | succ m ih =>
    obtain ⟨fr, short, small, prev⟩ := ih
    obtain ⟨fresh, d, l, err⟩ := refineOnce_spec hb step _ fr
    rw [refineTree, Nat.succ_mul, pow_succ s]
    refine ⟨fresh, d.trans (Nat.add_le_add_right short _),
      l.trans (Nat.mul_le_mul_right _ small), ?_⟩
    intro _
    cases m with
    | zero =>
      rw [refineTree, refineOnce, pow_one]
      change error f blank (prune (fit (rest f blank)) blank) ≤ _
      rw [error_prune_eq]
      exact (step blank).2.2.trans (by linarith only [ha])
    | succ m =>
      simp only [error, rest_blank] at err
      have decay := mul_le_mul_of_nonneg_left (prev (Nat.succ_pos m)) hb
      have slack := mul_le_mul_of_nonneg_right half ha
      rw [pow_succ β]
      linarith only [err, decay, slack]

/-- Positive-influence fits on restricted targets give a fresh ordinary
tree. The relative bound starts at the minority probability. -/
theorem refineTree_of_supported_pos (t : DT I) (size : t.leaves ≤ s)
    (m : ℕ) (hm : 0 < m) (hb : 0 ≤ β) (half : β ≤ 1/2) (ha : 0 ≤ α)
    (step : ∀ v : DT I, v.leaves ≤ s →
      (fit v.run).leaves ≤ s ∧ depth (fit v.run) ≤ h ∧
      Supported (fun G i => 0 < influence v.run G i) blank (fit v.run) ∧
      dist v.run (fit v.run).run ≤ β * minority v.run blank + α) :
    Fresh (refineTree fit t.run m) blank ∧ depth (refineTree fit t.run m) ≤ m * h ∧
    (refineTree fit t.run m).leaves ≤ s^m ∧
    dist t.run (refineTree fit t.run m).run ≤ β^m * minority t.run blank + 2 * α := by
  obtain ⟨fr, short, small, bound⟩ :=
    refineTree_spec m hb half ha (fit_on_face t size step)
  exact ⟨fr, short, small, bound hm⟩

/-- A uniform bound also covering zero rounds and its arbitrary starting bit. -/
theorem refineTree_of_supported (t : DT I) (size : t.leaves ≤ s)
    (m : ℕ) (hb : 0 ≤ β) (half : β ≤ 1/2) (ha : 0 ≤ α)
    (step : ∀ v : DT I, v.leaves ≤ s →
      (fit v.run).leaves ≤ s ∧ depth (fit v.run) ≤ h ∧
      Supported (fun G i => 0 < influence v.run G i) blank (fit v.run) ∧
      dist v.run (fit v.run).run ≤ β * minority v.run blank + α) :
    Fresh (refineTree fit t.run m) blank ∧ depth (refineTree fit t.run m) ≤ m * h ∧
    (refineTree fit t.run m).leaves ≤ s^m ∧
    dist t.run (refineTree fit t.run m).run ≤ β^m + 2 * α := by
  obtain ⟨fr, short, small, bound⟩ :=
    refineTree_spec m hb half ha (fit_on_face t size step)
  refine ⟨fr, short, small, ?_⟩
  rcases m.eq_zero_or_pos with rfl | pos
  · rw [pow_zero]
    exact (dist_le_one _ _).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two ha))
  have one : minority t.run blank ≤ 1 := (minority_le _ _ false).trans (dist_le_one _ _)
  exact (bound pos).trans (add_le_add
    (mul_le_of_le_one_right (pow_nonneg hb m) one) le_rfl)

omit [Fintype I] in
/-- Each round calls the fit once per preceding leaf. Count ordinary
leaves, including separate copies of identical subtrees. -/
theorem refineTree_calls_le (m : ℕ) (hs : 1 ≤ s)
    (small : ∀ j, (refineTree fit f j).leaves ≤ s^j) :
    ∑ j ∈ Finset.range m, (refineTree fit f j).leaves ≤ m * s^m := by
  calc
    _ ≤ ∑ _j ∈ Finset.range m, s^m := by
      apply Finset.sum_le_sum
      intro j hj
      exact (small j).trans (Nat.pow_le_pow_right hs (Finset.mem_range.mp hj).le)
    _ = _ := by simp

end Direct.Fit
