import Direct.RepeatCoinPathMass

/-!
# Statistical cost of fair promotions

Each internal vertex of the comparison tree receives its own nonnegative
budget, indexed by the original address. Only the sum over the entire
truncated tree needs a budget bound. A policy and the set of billed skips
can be chosen after seeing those budgets.

The unate estimate uses the joint residual mass. For a general target the
estimate is linear in the local budget. Both account for every prior
promotion, even those for which no extra statistical cost was incurred.
-/

open Finset UniformBarrier Real
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut Prune

variable {I : Type}

/-- Sum over all original internal vertices strictly above the cutoff. -/
def vertexSum (B : List Bool → ℝ) : ℕ → DT I → List Bool → ℝ
  | 0, _, _ => 0
  | _+1, .leaf _, _ => 0
  | d+1, .ask _ l r, q =>
    B q + (vertexSum B d l (q ++ [false]) + vertexSum B d r (q ++ [true]))

theorem vertexSum_nonneg {B : List Bool → ℝ} (hB : ∀ q, 0 ≤ B q)
    (d : ℕ) (t : DT I) (q : List Bool) : 0 ≤ vertexSum B d t q := by
  induction d generalizing t q with
  | zero => exact le_rfl
  | succ d ih =>
    cases t with
    | leaf => exact le_rfl
    | ask _ l r => exact add_nonneg (hB _) (add_nonneg (ih l _) (ih r _))

variable [DecidableEq I] {B : List Bool → ℝ}

/-- The same original address cannot consume a budget twice. -/
theorem entries_budget (hB : ∀ q, 0 ≤ B q)
    (d : ℕ) (t : DT I) (p : Plan I) (q : List Bool) (F : Face I) (j : ℕ) :
    total (entries d t p q F j) (fun e => B e.address) ≤ vertexSum B d t q := by
  induction d generalizing t q F j with
  | zero => exact le_rfl
  | succ d ih =>
    cases t with
    | leaf => exact le_rfl
    | ask i l r =>
      have il := ih l (q ++ [false])
      have ir := ih r (q ++ [true])
      rw [entries,vertexSum]
      cases p q F i with
      | keep =>
        refine le_trans ?_ (le_add_of_nonneg_left (hB q))
        cases F i with
        | none =>
          rw [total_append]
          exact add_le_add (il _ _) (ir _ _)
        | some b =>
          cases b
          · exact (il F j).trans (le_add_of_nonneg_right (vertexSum_nonneg hB _ _ _))
          exact (ir F j).trans (le_add_of_nonneg_left (vertexSum_nonneg hB _ _ _))
      | skip bill =>
        rw [total_append,total_append]
        refine add_le_add ?_ (add_le_add (il _ _) (ir _ _))
        cases bill <;> simp [total,hB]

variable {D : ℕ} {t : DT I} {p : Plan I} {U : List (Entry I)}
    {N : ℝ}

/-- The local confidence parameter divided by the batch size N. -/
def rate (B : List Bool → ℝ) (N : ℝ) (e : Entry I) : ℝ :=
  (1 + e.prior) * B e.address / N

/-- Charge a vertex only when its preceding promotions reach it. -/
def charge (V : List (Entry I)) (cost : Entry I → ℝ) : ℝ :=
  total V fun e => weight e.prior * cost e

theorem total_div {α : Type} (V : List α) (f : α → ℝ) (c : ℝ) :
    total V (fun x => f x / c) = total V f / c := by
  simp only [total_fin,div_eq_mul_inv,Finset.sum_mul]

theorem bill_limit (sub : U.Sublist (billed D t p)) (hB : ∀ q, 0 ≤ B q) :
    total U (fun e => B e.address) ≤ vertexSum B D t [] :=
  (total_sublist _ sub (fun _ => hB _)).trans (entries_budget hB D t p [] blank 0)

theorem linear_charge (sub : U.Sublist (billed D t p)) (hB : ∀ q, 0 ≤ B q) (hN : 0 ≤ N) :
    charge U (rate B N) ≤ vertexSum B D t [] / N := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (bill_limit sub hB) hN)
  rw [← total_div]
  apply total_mono
  intro e _
  rw [rate,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (hB _) (linear_weight _)) hN

/-- For arbitrary targets the statistical threshold is sixteen times
the linear radius. Taking half the threshold gives this charge. -/
theorem arbitrary_charge (sub : U.Sublist (billed D t p))
    (hB : ∀ q, 0 ≤ B q) (hN : 0 ≤ N) :
    8 * charge U (fun e => 4 * rate B N e) ≤ 32 * (vertexSum B D t [] / N) := by
  have h : charge U (fun e => 4 * rate B N e) = 4 * charge U (rate B N) := by
    unfold charge
    rw [← total_scale]
    simp only [mul_left_comm (4 : ℝ)]
  rw [h]
  linarith only [linear_charge sub hB hN]

variable [Fintype I]

/-- Cauchy pairs the squared survival cost, including the linear
factor in the number of skips, with the sum of the original budgets. -/
theorem root_charge_sq (sub : U.Sublist (billed D t p))
    (R : Finset (Input I)) (hB : ∀ q, 0 ≤ B q) (hN : 0 ≤ N) :
    charge U (fun e => √(mass R e.face * rate B N e)) ^ 2 ≤
      4 * mass R blank * (vertexSum B D t [] / N) := by
  let f : Entry I → ℝ := fun e => weight e.prior * √((1 + e.prior) * mass R e.face)
  let g : Entry I → ℝ := fun e => √(B e.address / N)
  have pos (e : Entry I) : 0 ≤ (1 + (e.prior : ℝ)) * mass R e.face :=
    mul_nonneg (by positivity) (mass_nonneg _ _)
  have first (e : Entry I) :
      weight e.prior * √(mass R e.face * rate B N e) = f e * g e := by
    unfold f g
    rw [mul_assoc, ← Real.sqrt_mul (pos e)]
    congr 2
    unfold rate
    ring
  have left (e : Entry I) :
      f e ^ 2 = weight e.prior ^ 2 * (1 + e.prior) * mass R e.face := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (pos e),mul_assoc]
  have right (e : Entry I) : g e ^ 2 = B e.address / N :=
    Real.sq_sqrt (div_nonneg (hB _) hN)
  unfold charge
  simp only [first]
  refine (total_cauchy U f g).trans ?_
  simp only [left,right,total_div]
  exact mul_le_mul (weighted_mass sub R) (div_le_div_of_nonneg_right (bill_limit sub hB) hN)
    (div_nonneg (total_nonneg _ _ (fun _ => hB _)) hN)
    (mul_nonneg (by norm_num) (mass_nonneg _ _))

def radius (R : Finset (Input I)) (B : List Bool → ℝ) (N : ℝ) (e : Entry I) :=
  3 * √(mass R e.face * rate B N e) + 3 * rate B N e

/-- For unate targets the threshold is four times the radius. -/
theorem unate_charge (sub : U.Sublist (billed D t p))
    (R : Finset (Input I)) (hB : ∀ q, 0 ≤ B q) (hN : 0 ≤ N) :
    2 * charge U (radius R B N) ≤
      6 * √(4 * mass R blank * (vertexSum B D t [] / N)) +
      6 * (vertexSum B D t [] / N) := by
  have h : charge U (radius R B N) =
      3 * charge U (fun e => √(mass R e.face * rate B N e)) +
      3 * charge U (rate B N) := by
    unfold charge radius
    simp only [mul_add,mul_left_comm _ (3 : ℝ),total_add,total_scale]
  rw [h]
  linarith only [Real.le_sqrt_of_sq_le (root_charge_sq sub R hB hN),
    linear_charge sub hB hN]

end Direct.Repetition.CoinPath
