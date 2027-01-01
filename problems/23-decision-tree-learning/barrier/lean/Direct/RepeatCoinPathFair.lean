import Direct.RepeatCoinPathCost

/-!
# The fair promotion recurrence

A retained question preserves both compatible subtrees. A skipped question
promotes one child with equal probabilities. Every billed occurrence
pays a joint cost, so the retained reach mass is already included.
This gives an exact equality between the recursive fair average and
the weighted sum over the original occurrences.
-/

open UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut Prune

variable {I : Type} [DecidableEq I]

/-- Average total joint cost under fair child promotion. -/
def fairCost (g : Entry I → ℝ) :
    ℕ → DT I → Plan I → List Bool → Face I → ℕ → ℝ
  | 0, _, _, _, _, _ => 0
  | _+1, .leaf _, _, _, _, _ => 0
  | d+1, .ask i l r, p, q, F, j =>
    match p q F i with
    | .keep =>
      match F i with
      | none =>
        fairCost g d l p (q ++ [false]) (pin F i false) j +
        fairCost g d r p (q ++ [true]) (pin F i true) j
      | some false => fairCost g d l p (q ++ [false]) F j
      | some true => fairCost g d r p (q ++ [true]) F j
    | .skip bill =>
      (if bill then g ⟨q,F,i,j⟩ else 0) +
      (fairCost g d l p (q ++ [false]) F (j+1) +
       fairCost g d r p (q ++ [true]) F (j+1)) / 2

theorem fairCost_entries (g : Entry I → ℝ) (d : ℕ) (t : DT I)
    (p : Plan I) (q : List Bool) (F : Face I) (j : ℕ) :
    charge (entries d t p q F j) g = weight j * fairCost g d t p q F j := by
  unfold charge
  induction d generalizing t q F j with
  | zero => simp [entries,total,fairCost]
  | succ d ih =>
    cases t with
    | leaf => simp [entries,total,fairCost]
    | ask i l r =>
      rw [entries,fairCost]
      cases p q F i with
      | keep =>
        cases F i with
        | none => rw [total_append,ih,ih,mul_add]
        | some b => cases b <;> exact ih _ _ _ _
      | skip bill =>
        rw [total_append,total_append,ih,ih]
        cases bill <;> simp [total,weight,pow_succ] <;> ring

theorem fairCost_eq (g : Entry I → ℝ) (D : ℕ) (t : DT I) (p : Plan I) :
    fairCost g D t p [] blank 0 = charge (billed D t p) g := by
  rw [billed,fairCost_entries,weight,pow_zero,one_mul]

omit [DecidableEq I] in
theorem charge_mono {U : List (Entry I)} {g h : Entry I → ℝ}
    (le : ∀ e ∈ U, g e ≤ h e) :
    charge U g ≤ charge U h :=
  total_mono _ _ fun _ he => mul_le_mul_of_nonneg_left (le _ he) (weight_nonneg _)

omit [DecidableEq I] in
theorem charge_scale (U : List (Entry I)) (c : ℝ) (g : Entry I → ℝ) :
    charge U (fun e => c * g e) = c * charge U g := by
  unfold charge
  rw [← total_scale]
  congr 1
  funext e
  ring

end Direct.Repetition.CoinPath
