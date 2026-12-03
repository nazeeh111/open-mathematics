import Lean

namespace DecisionTreeLearning.XorDeadlines

/-- Total query allowance through stages with budgets 1,2,...,2^k. -/
def through : Nat → Nat
  | 0 => 1
  | k + 1 => through k + 2 ^ (k + 1)

theorem through_exact (k : Nat) : through k + 1 = 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [through, Nat.pow_succ]
    omega

/-- A positive deadline is reached by a dyadic stage at total cost at most
four times the deadline. Truncating a final budget only decreases its cost. -/
theorem dyadic_deadline (t : Nat) (positive : 0 < t) :
    ∃ k : Nat, t ≤ 2 ^ k ∧ through k ≤ 4 * t := by
  suffices tight : ∃ k : Nat, t ≤ 2 ^ k ∧ 2 ^ k < 2 * t by
    obtain ⟨k, high, low⟩ := tight
    exact ⟨k, high, by have := through_exact k; omega⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      exact ⟨0, by decide, by decide⟩
    obtain ⟨k, high, low⟩ := ih (by omega)
    by_cases hits : t + 1 ≤ 2 ^ k
    · exact ⟨k, hits, by omega⟩
    · exact ⟨k + 1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩

/-- A finite adaptive query policy. A leaf claims certification of the
current state. A query may depend on all earlier answers via its subtree. -/
inductive Policy (Query : Type) where
  | stop
  | ask (q : Query) (lo hi : Policy Query)

/-- Uniform fair branches, counted on a common denominator 2^d. -/
def successes {Q S : Type} (child : S → Q → Bool → S) (done_ : S → Bool) :
    Nat → S → Policy Q → Nat
  | 0, s, _ => if done_ s then 1 else 0
  | d + 1, s, .stop => if done_ s then 2 ^ (d+1) else 0
  | d + 1, s, .ask q lo hi =>
    successes child done_ d (child s q false) lo +
    successes child done_ d (child s q true) hi

/-- Bellman upper bound in integer units. If potential dominates stopping
and the sum of both continuation potentials for every first query, it
bounds every adaptive policy, with arbitrary state and horizon. The
probabilistic construction of the convolution potential is external. -/
theorem adaptive_upper {Q S : Type} (child : S → Q → Bool → S)
    (done_ : S → Bool) (potential : Nat → S → Nat)
    (terminal : ∀ d s, (if done_ s then 2 ^ d else 0) ≤ potential d s)
    (branch : ∀ d s q, potential d (child s q false) +
      potential d (child s q true) ≤ potential (d+1) s) :
    ∀ d s p, successes child done_ d s p ≤ potential d s := by
  intro d
  induction d with
  | zero => intro s p; simpa [successes] using terminal 0 s
  | succ d ih =>
    intro s p
    cases p with
    | stop => exact terminal _ _
    | ask q lo hi =>
      exact Nat.le_trans (Nat.add_le_add (ih _ lo) (ih _ hi)) (branch d s q)

/-- Multiplicities correspond to outcomes of the other independent blocks.
The local scores use a common denominator: the parent contributes twice
its score when the two equiprobable first-answer branches are added. -/
def weighted {A : Type} (score : A → Nat) : List (A × Nat) → Nat
  | [] => 0
  | (a, multiplicity) :: rest => multiplicity * score a + weighted score rest

theorem mixture_branch {A : Type} (parent lo hi : A → Nat)
    (localBound : ∀ a, lo a + hi a ≤ 2 * parent a) (outcomes : List (A × Nat)) :
    weighted lo outcomes + weighted hi outcomes ≤ 2 * weighted parent outcomes := by
  induction outcomes with
  | nil => simp [weighted]
  | cons entry rest ih =>
    obtain ⟨a, m⟩ := entry
    have h := Nat.mul_le_mul_left m (localBound a)
    rw [Nat.mul_add, ← Nat.mul_assoc m 2, Nat.mul_comm m 2, Nat.mul_assoc] at h
    simp only [weighted, Nat.mul_add]
    omega

#print axioms mixture_branch
#print axioms dyadic_deadline
#print axioms adaptive_upper

end DecisionTreeLearning.XorDeadlines
