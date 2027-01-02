import Direct.SectionFitPath
import Direct.FitOpt

/-!
# Comparing a fit with an exact tree

A comparison leaf is either already exact or pays for a constant
where a test cannot be used. This bounds its estimated cost directly.
Only the fitted tree needs the transfer from estimated to true loss.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit
open Direct.Fit Repetition Repetition.Cut Repetition.Prune

variable {I : Type} [Fintype I] [LinearOrder I] {U : Finset (Face I)}
    {E : Finset (Input I)} {F : Face I} {i : I} {d s : ℕ}
    {f : Input I → Bool} {c : Face I → Bool → ℚ} {η : ℚ}

/-- The optimizer checks freshness separately. -/
def allow (U : Finset (Face I)) (F : Face I) (i : I) : Bool :=
  decide (∀ b, pin F i b ∈ U)

theorem allow_iff : allow U F i = true ↔ ∀ b, pin F i b ∈ U := by
  rw [allow, decide_eq_true_eq]

/-- Properties needed of the two constant scores on a listed face. -/
structure Estimates (U : Finset (Face I)) (f : Input I → Bool)
    (c : Face I → Bool → ℚ) (η : ℚ) : Prop where
  stop : ∀ F ∈ U, ∃ b, c F b ≤ 1/2
  pure : ∀ F ∈ U, ∀ b, (∀ x, Fits F x → f x = b) → c F b = 0
  loss : ∀ F ∈ U, ∀ b, error f F (.leaf b) ≤ c F b + η

/-- Prune the comparison tree at its first unavailable split or at
depth `d`. Only an original path must have a description. -/
theorem Estimates.compare (est : Estimates U f c η) (t : DT I) (mem : F ∈ U)
    (fr : Fresh t F) (same : ∀ x, Fits F x → t.run x = f x)
    (cover : Covers U E F t d) :
    ∃ o, Opt.Feasible (allow U) F d t.leaves o ∧
      Opt.score c F o ≤ allowance E F t d := by
  induction t generalizing F d with
  | leaf b =>
    refine ⟨.leaf b, ⟨fr, Nat.zero_le _, le_rfl, True.intro⟩, ?_⟩
    rw [Opt.score_leaf, est.pure F mem b (fun x h => (same x h).symm),
      allowance, unresolved, zero_div, add_zero]
    exact missed_nonneg _ _
  | ask i l r il ir =>
    have stop (cost : 1/2 ≤ allowance E F (.ask i l r) d) :
        ∃ o, Opt.Feasible (allow U) F d (Tree.ask i l r).leaves o ∧
          Opt.score c F o ≤ allowance E F (.ask i l r) d := by
      obtain ⟨b, hb⟩ := est.stop F mem
      exact ⟨.leaf b, ⟨True.intro, Nat.zero_le _, Optimize.leaves_pos _, True.intro⟩,
        hb.trans cost⟩
    cases d with
    | zero =>
      apply stop
      rw [allowance, unresolved]
      exact le_add_of_nonneg_left (missed_nonneg _ _)
    | succ d =>
      rw [Fresh] at fr
      by_cases ok : ∀ b, pin F i b ∈ U
      · obtain ⟨lo, hi⟩ := exact_children fr.1 same
        obtain ⟨u, hu, cu⟩ := il (ok false) fr.2.1 lo cover.left
        obtain ⟨v, hv, cv⟩ := ir (ok true) fr.2.2 hi cover.right
        refine ⟨.ask i u v, ⟨⟨fr.1, hu.fresh, hv.fresh⟩,
          Nat.succ_le_succ (max_le hu.short hv.short), Nat.add_le_add hu.size hv.size,
          ⟨allow_iff.mpr ok, hu.supported, hv.supported⟩⟩, ?_⟩
        rw [Opt.score_ask, allowance_split E fr.1]
        exact div_le_div_of_nonneg_right (add_le_add cu cv) zero_le_two
      · obtain ⟨b, absent⟩ := not_forall.mp ok
        apply stop
        exact (cover.blocked fr.1 b absent).trans
          (le_add_of_nonneg_right (div_nonneg (unresolved_nonneg _ _) zero_le_two))

theorem Estimates.total (est : Estimates U f c η) (o : DT I) (mem : F ∈ U)
    (fr : Fresh o F) (pass : Supported (fun G j => allow U G j = true) F o) :
    error f F o ≤ Opt.score c F o + η := by
  induction o generalizing F with
  | leaf b => exact est.loss F mem b
  | ask j l r il ir =>
    obtain ⟨a, hl, hr⟩ := fr
    obtain ⟨ok, pl, pr⟩ := pass
    have low := il (allow_iff.mp ok false) hl pl
    have high := ir (allow_iff.mp ok true) hr pr
    rw [Opt.score_ask]
    linarith only [low, high, error_ask f a l r]

/-- Actual entries in the depth-indexed tables, including discarded options. -/
def entries (U : Finset (Face I)) (c : Face I → Bool → ℚ) (d s : ℕ) : ℕ :=
  ∑ n ∈ range (d+1), (Opt.table (allow U) c s (d-n) (Opt.frontier (allow U) n)).length

theorem entries_bound (root : blank ∈ U) (c : Face I → Bool → ℚ) (d s : ℕ) :
    entries U c d s ≤ U.card * s := by
  apply Opt.cell_count_le
  intro G reached _
  cases reached with
  | root => exact root
  | @step _ _ b _ pass => exact allow_iff.mp pass.2 b

/-- The optimizer receives the face set, scores and integer budgets alone. -/
theorem Estimates.solve (est : Estimates U f c η) (root : blank ∈ U)
    (t : DT I) (fr : Fresh t blank) (same : ∀ x, t.run x = f x)
    (size : t.leaves ≤ s) (cover : Covers U E blank t d) :
    let o := Opt.solve (allow U) c d s
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
    dist f o.run ≤ allowance E blank t d + η := by
  have pos : 1 ≤ s := Nat.le_trans (Optimize.leaves_pos t) size
  obtain ⟨u, hu, cost⟩ := est.compare t root fr (fun x _ => same x) cover
  obtain ⟨fresh, dep, cap, pass, best⟩ := Opt.solve_spec (allow U) c d pos
  have le := best u hu.fresh hu.short (hu.size.trans size) hu.supported
  have high := est.total _ root fresh pass
  rw [error, rest_blank, rest_blank] at high
  exact ⟨fresh, dep, cap, high.trans (add_le_add (le.trans cost) le_rfl)⟩

end Direct.Section.Fit
