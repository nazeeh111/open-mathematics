import Mathlib.Data.Nat.Basic

/-! Exact finite-law interpretation and a false comparison.
Entries of a list are sampled uniformly with replacement, so a repeated
entry represents its multiplicity. Scores are unnormalised sums over all
input sequences of the indicated length.
-/
namespace Prophet58.Example

inductive Strategy where
  | stop
  | play (select : ℕ → Bool) (follow : ℕ → Strategy)

/-- Sum over the list, retaining multiplicities. -/
def total (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_mono {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) (xs : List ℕ) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem total_eq {f g : ℕ → ℕ} (h : ∀ i, f i = g i) (xs : List ℕ) :
    total f xs = total g xs := by rw [funext h]

def score (xs : List ℕ) : ℕ → ℕ → Strategy → ℕ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | _+1, _+1, .stop => 0
  | n+1, k+1, .play a T =>
      total (fun i => if a i then i*xs.length^n+score xs n k (T i)
                    else score xs n (k+1) (T i)) xs

def bellman (xs : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, k+1 =>
      total (fun i => max (i*xs.length^n+bellman xs n k) (bellman xs n (k+1))) xs

theorem upper (xs : List ℕ) (n k : ℕ) (T : Strategy) :
    score xs n k T ≤ bellman xs n k := by
  induction n generalizing k T with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      cases T with
      | stop => exact Nat.zero_le _
      | play a T =>
        simp only [score,bellman]
        apply total_mono
        intro i
        split
        · exact Nat.le_trans (Nat.add_le_add_left (ih k (T i)) _) (le_max_left _ _)
        · exact Nat.le_trans (ih (k+1) (T i)) (le_max_right _ _)

def best (xs : List ℕ) : ℕ → ℕ → Strategy
  | 0, _ => .stop
  | _+1, 0 => .stop
  | n+1, k+1 =>
    .play (fun i => decide (bellman xs n (k+1) ≤ i*xs.length^n+bellman xs n k))
      (fun i => if bellman xs n (k+1) ≤ i*xs.length^n+bellman xs n k then best xs n k
                else best xs n (k+1))

theorem attained (xs : List ℕ) (n k : ℕ) :
    score xs n k (best xs n k) = bellman xs n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [best,score,bellman,decide_eq_true_eq]
      apply total_eq
      intro i
      by_cases h : bellman xs n (k+1) ≤ i*xs.length^n+bellman xs n k
      · simp only [if_pos h, ih, max_eq_left h]
      · simp only [if_neg h, ih, max_eq_right (le_of_not_ge h)]

def words (xs : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => xs.flatMap (fun i => (words xs n).map (i :: ·))

def topTwo : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | i::is =>
    let t := topTwo is
    (max i t.1, max (min i t.1) t.2)

def prophet (xs : List ℕ) (n : ℕ) : ℕ :=
  ((words xs n).map (fun w => (topTwo w).1+(topTwo w).2)).sum

def sample : List ℕ := [0,1,2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem two_choice_test :
    bellman sample 4 2 = 234 ∧ prophet sample 4 = 250 ∧
    bellman sample 5 2 = 768 ∧ prophet sample 5 = 816 := by decide

theorem fixed_law_reversal :
    score sample 4 2 (best sample 4 2) * prophet sample 5 <
    score sample 5 2 (best sample 5 2) * prophet sample 4 := by
  obtain ⟨a,b,c,d⟩ := two_choice_test
  rw [attained,attained,a,b,c,d]
  decide

end Prophet58.Example
