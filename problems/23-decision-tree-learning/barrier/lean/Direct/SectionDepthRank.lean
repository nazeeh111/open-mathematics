import Direct.BudgetProjection
import Direct.BudgetDemand
import Direct.RepeatPruneMass
import Direct.SectionDepthExpand
import Mathlib.Data.Nat.Log

/-!
# Projecting an ordinary comparison tree onto the logical slots

The weighted projection in `Direct.Budget` already accounts for all
interleavings of tests in different blocks. We connect its tree type to
the one used for learning and discharge its freshness, representation
and realizability conditions. Its rank bound saves one extra unit before
division, with truncated subtraction for a constant.
-/

open UniformBarrier
namespace Direct.Section.Depth
open Repetition.Cut

variable {I J : Type}

private def comparison : DT I → Budget.Tree I
  | .leaf b => .leaf b
  | .ask i l r => .ask i (comparison l) (comparison r)

private def ordinary : Budget.Tree I → DT I
  | .leaf b => .leaf b
  | .ask i l r => .ask i (ordinary l) (ordinary r)

/-- Strahler number of the actual tree, with leaves of rank zero. -/
def strahler (t : DT I) : ℕ := (comparison t).rank

theorem strahler_leaf (b : Bool) : strahler (Tree.leaf b : DT I) = 0 := rfl

theorem strahler_ask (i : I) (l r : DT I) :
    strahler (.ask i l r) =
      if strahler l = strahler r then strahler l + 1 else max (strahler l) (strahler r) :=
  rfl

/-- Lower bound on the minimum over all computing trees, allowing repeats. -/
def RankAtLeast (f : Input I → Bool) (k : ℕ) : Prop :=
  ∀ t : DT I, t.run = f → k ≤ strahler t

private theorem comparison_read (t : DT I) : (comparison t).read = t.run := by
  induction t with
  | leaf => rfl
  | ask i l r il ir =>
    funext x
    rw [comparison, Budget.Tree.read_ask, Tree.run, il, ir]

/-- Each sensitive coordinate is tested on the path of that input. -/
theorem sensitive_cost [DecidableEq I] (w : I → ℕ) (t : DT I) (x : Input I)
    (S : Finset I) (flip : ∀ i ∈ S, t.run (Function.update x i (!x i)) ≠ t.run x) :
    ∑ i ∈ S, w i ≤ pathCost w t := by
  have eq : (comparison t).depth w = pathCost w t := by
    clear flip
    induction t with
    | leaf => rfl
    | ask i l r il ir => rw [comparison, Budget.Tree.depth, pathCost, il, ir]
  rw [← eq]
  apply Budget.sensitive (comparison t) w x S
  rwa [comparison_read]

private theorem comparison_volume (t : DT I) : (comparison t).volume = t.leaves := by
  induction t with
  | leaf => rfl
  | ask i l r il ir => rw [comparison, Budget.Tree.volume, Tree.leaves, il, ir]

private theorem comparison_ordinary (t : Budget.Tree I) : comparison (ordinary t) = t := by
  induction t with
  | leaf => rfl
  | ask i l r il ir => rw [ordinary, comparison, il, ir]

private theorem ordinary_run (t : Budget.Tree I) : (ordinary t).run = t.read := by
  rw [← comparison_read, comparison_ordinary]

private theorem ordinary_cost (t : Budget.Tree I) (w : I → ℕ) :
    pathCost w (ordinary t) = t.depth w := by
  induction t with
  | leaf => rfl
  | ask i l r il ir => rw [ordinary, pathCost, Budget.Tree.depth, il, ir]

private theorem comparison_free [DecidableEq I] {t : DT I} {A : Face I}
    (fr : Fresh t A) (P : I → Prop) (free : ∀ i, A i = none → P i) :
    (comparison t).only P := by
  induction t generalizing A with
  | leaf => exact True.intro
  | ask i l r il ir =>
    rw [Fresh] at fr
    have step (b : Bool) (j : I) (h : pin A i b j = none) : P j := by
      by_cases e : j = i
      · exact e.symm ▸ free i fr.1
      exact free j (by simpa [pin,e] using h)
    exact ⟨free i fr.1, il fr.2.1 (step false), ir fr.2.2 (step true)⟩

private theorem comparison_fresh [DecidableEq I] {t : DT I} {A : Face I} (fr : Fresh t A) :
    (comparison t).fresh := by
  induction t generalizing A with
  | leaf => exact True.intro
  | ask i l r il ir =>
    rw [Fresh] at fr
    have step (b : Bool) (j : I) (h : pin A i b j = none) : j ≠ i := by
      rintro rfl
      simp [pin] at h
    exact ⟨il fr.2.1, ir fr.2.2, comparison_free fr.2.1 _ (step false),
      comparison_free fr.2.2 _ (step true)⟩

private theorem represented_budget [Fintype I] (f : Input I → Bool) :
    Budget.Represented f := by
  classical
  obtain ⟨t, ht⟩ := represented f
  exact ⟨_, comparison t, (comparison_read t).trans ht, rfl⟩

/-- On a finite cube this is exactly the optimum rank of the rule. -/
theorem rank_iff [Fintype I] {f : Input I → Bool} {k : ℕ} :
    RankAtLeast f k ↔ k ≤ Budget.best f := by
  constructor
  · intro h
    obtain ⟨t, eq, small⟩ := Budget.attains (represented_budget f)
    have le := h (ordinary t) ((ordinary_run t).trans eq)
    rwa [strahler, comparison_ordinary, small] at le
  · intro le t eq
    exact le.trans (Budget.best_le (comparison t) ((comparison_read t).trans eq))

private theorem onto {G : Budget.Family I J} (pos : ∀ i, 0 < Budget.best (G i))
    (y : Input I) : ∃ z, Budget.labels G z = y := by
  choose x hx using fun i => Budget.both_outputs (pos i) (y i)
  exact ⟨fun p => x p.1 p.2, funext hx⟩

variable [DecidableEq I] [Fintype J] {F : Input I → Bool} {G : I → Input J → Bool}
    {k s : ℕ}

/-- The raw comparison may have repeated questions, and gates may use
any subset of their own block. Charge each logical question its own
rank floor minus one. The tree is exact on every logical word. -/
theorem disjoint_weighted {w : I → ℕ} (ranks : ∀ i, RankAtLeast (G i) (w i + 1))
    (raw : DT (I × J)) (size : raw.leaves ≤ s)
    (computes : ∀ z, raw.run z = F fun i => G i fun j => z (i,j)) :
    ∃ t : DT I, Fresh t blank ∧ t.run = F ∧ pathCost w t ≤ Nat.log 2 s - 1 := by
  classical
  let u := prune raw blank
  have fr : (comparison u).fresh := comparison_fresh (prune_fresh raw blank)
  have sep : Budget.Separates G (fun x b => b = F x) (comparison u) := by
    intro z
    rw [comparison_read, show u = prune raw blank from rfl,
      prune_run _ (show Fits blank z from by simp [Fits, blank])]
    exact computes z
  obtain ⟨v,_,used,weight,correct⟩ :=
    Budget.projection _ fr (fun i => represented_budget (G i)) sep
  have floor (i : I) : w i + 1 ≤ Budget.best (G i) := rank_iff.mp (ranks i)
  have cost : v.depth w ≤ v.depth (Budget.price G) := by
    apply v.depth_mono
    apply v.only_mono used
    intro i _
    unfold Budget.price
    have := floor i
    omega
  have vol : (comparison u).volume ≤ s := by
    rw [comparison_volume]
    exact (Repetition.Prune.leaves_prune raw blank).trans size
  have log := Nat.le_log_of_pow_le Nat.one_lt_two ((Budget.rank_volume _).trans vol)
  refine ⟨prune (ordinary v) blank, prune_fresh _ _, ?_, ?_⟩
  · funext x
    obtain ⟨z, hz⟩ := onto (fun i => (Nat.succ_pos _).trans_le (floor i)) x
    rw [prune_run _ (show Fits blank x from by simp [Fits, blank]), ordinary_run, ← hz]
    exact correct z
  · apply le_trans (prune_cost _ _ _)
    rw [ordinary_cost]
    exact cost.trans ((v.charged _).trans (Nat.sub_le_sub_right (weight.trans log) 1))

/-- Uniform cost per logical question. -/
theorem disjoint_charge (hk : 1 ≤ k) (ranks : ∀ i, RankAtLeast (G i) k)
    (raw : DT (I × J)) (size : raw.leaves ≤ s)
    (computes : ∀ z, raw.run z = F fun i => G i fun j => z (i,j)) :
    ∃ t : DT I, Fresh t blank ∧ t.run = F ∧ depth t * (k - 1) ≤ Nat.log 2 s - 1 := by
  have h (i : I) : RankAtLeast (G i) (k - 1 + 1) := by
    rw [Nat.sub_add_cancel hk]
    exact ranks i
  simpa only [pathCost_constant] using
    disjoint_weighted (w := fun _ => k - 1) h raw size computes

end Direct.Section.Depth
