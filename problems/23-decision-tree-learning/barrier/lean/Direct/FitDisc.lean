import Direct.FitDiscBase

/-!
# Discrepancy bounds for label and edge observations

For two trees, each pair of paths specifies a subcube, possibly empty.
Inducting through both trees adds the discrepancies of the disjoint
parts. A constant prediction uses one path in the second tree. An edge
uses two copies of the target, restricted to opposite endpoints.
-/

open Finset UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
  {W : J → Input I} {δ : ℚ}

private def mask (C : Finset (Input I)) (g : Input I → ℚ) (x : Input I) : ℚ :=
  if x ∈ C then g x else 0

/-- The bound holds after intersecting the event with any subcube.
Both averages retain the denominator of the entire sample space. -/
private def Controlled (W : J → Input I) (g : Input I → ℚ) (d : ℚ) : Prop :=
  ∀ (C : Finset (Input I)) (S : Finset I), Cell C S →
    |empirical W (mask C g) - avg (mask C g)| ≤ d

private theorem controlled_split {g l r : Input I → ℚ} {a b : ℚ} (i : I)
    (branch : ∀ x, g x = if x i then r x else l x)
    (hl : Controlled W l a) (hr : Controlled W r b) : Controlled W g (a+b) := by
  intro C S hc
  have split : mask C g = fun x =>
      mask (C.filter fun y => y i = false) l x +
      mask (C.filter fun y => y i = true) r x := by
    funext x
    cases e : x i <;> simp [mask, branch, e]
  rw [split, avg_add, empirical, sum_add_distrib, add_div, ← sub_add_sub_comm]
  exact (abs_add_le _ _).trans
    (add_le_add (hl _ _ (hc.branch i false)) (hr _ _ (hc.branch i true)))

private theorem Regular.controls_pair (h : Regular W δ) (t u : DT I) :
    Controlled W (fun x => disagree (t.run x) (u.run x))
      ((t.leaves : ℚ) * u.leaves * δ) := by
  induction t with
  | leaf b =>
    induction u with
    | leaf c =>
      simp only [Tree.leaves, Nat.cast_one, one_mul]
      intro C S hc
      by_cases e : b = c
      · simpa [mask, Tree.run, disagree, e, empirical, avg] using h.nonneg
      · simpa [mask, Tree.run, disagree, e] using h.cell C S hc
    | ask i l r il ir =>
      simp only [Tree.leaves, Nat.cast_add, mul_add, add_mul]
      refine controlled_split i ?_ il ir
      intro x
      cases e : x i <;> simp [Tree.run, e]
  | ask i l r il ir =>
    simp only [Tree.leaves, Nat.cast_add, add_mul]
    refine controlled_split i ?_ il ir
    intro x
    cases e : x i <;> simp [Tree.run, e]

/-- Two trees evaluated on the same sampled word have disagreement
probability accurate to the product of their leaf counts times `δ`. -/
theorem Regular.disagree_le (h : Regular W δ) (t u : DT I) :
    |empirical W (fun x => disagree (t.run x) (u.run x)) - dist t.run u.run| ≤
      (t.leaves : ℚ) * u.leaves * δ := by
  have full (g : Input I → ℚ) : mask univ g = g := by
    funext x
    simp [mask]
  simpa only [full, dist] using h.controls_pair t u univ ∅ (by simp [Cell, Agrees])

/-- The label estimate pays for at most one path per target leaf. -/
theorem Regular.fee_le (h : Regular W δ) (t : DT I) {s : ℕ} (cap : t.leaves ≤ s)
    (F : Face I) (b : Bool) :
    |fee W t.run F b - error t.run F (.leaf b)| ≤ (s : ℚ) * δ := by
  have cmp := h.disagree_le (prune t F) (.leaf b)
  rw [run_prune, Tree.leaves, Nat.cast_one, mul_one] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((leaves_prune t F).trans cap)) h.nonneg)

/-- Restricting the tree first and then setting the endpoint is valid
even if `i` was already fixed in `F`. -/
theorem Regular.edge_le (h : Regular W δ) (t : DT I) {s : ℕ} (cap : t.leaves ≤ s)
    (F : Face I) (i : I) :
    |edge W t.run F i - influence t.run F i| ≤ (s : ℚ)^2 * δ := by
  let r (b : Bool) := prune (prune t F) (pin blank i b)
  have eval (b : Bool) : (r b).run = fixBit (rest t.run F) i b := by
    unfold r
    rw [run_prune, run_prune, rest_pin _ (F := blank) (i := i) rfl, rest_blank]
  have count (b : Bool) : ((r b).leaves : ℚ) ≤ s :=
    Nat.cast_le.mpr ((leaves_prune _ _).trans ((leaves_prune t F).trans cap))
  have cmp := h.disagree_le (r false) (r true)
  rw [eval, eval] at cmp
  rw [sq]
  exact cmp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (count false) (count true) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h.nonneg)

end Direct.Fit
