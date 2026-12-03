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

/-- The bound on possible marks in one block includes untouched blocks. -/
theorem twice_depth_le_power (h : Nat) : 2 * h ≤ 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases hz : h = 0
    · subst h; decide
    · rw [Nat.pow_succ]
      omega

def product : List Nat → Nat
  | [] => 1
  | h :: rest => h * product rest

/-- Multiplying the per-block counting bounds after clearing denominators:
the product of h_i / 2^h_i is at most 2^(-number of blocks). This is
the arithmetic step after establishing independent block marking. -/
theorem mark_product (hits : List Nat) :
    2 ^ hits.length * product hits ≤ 2 ^ hits.sum := by
  induction hits with
  | nil => decide
  | cons h hs ih =>
    simp only [List.length_cons, product, List.sum_cons, Nat.pow_succ,
      Nat.pow_add]
    calc
      (2 ^ hs.length * 2) * (h * product hs) =
          (2 * h) * (2 ^ hs.length * product hs) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 2 ^ h * 2 ^ hs.sum := Nat.mul_le_mul (twice_depth_le_power h) ih

/-- The indicator sum counts bad freezes, with multiplicities if desired. -/
def flag (p : Bool) : Nat := if p then 1 else 0

theorem weighted_mono {A : Type} (f g : A → Nat) (bound : ∀ a, f a ≤ g a)
    (outcomes : List (A × Nat)) : weighted f outcomes ≤ weighted g outcomes := by
  induction outcomes with
  | nil => simp [weighted]
  | cons entry rest ih =>
    obtain ⟨a, m⟩ := entry
    exact Nat.add_le_add (Nat.mul_le_mul_left m (bound a)) ih

theorem weighted_scale {A : Type} (c : Nat) (f : A → Nat) (outcomes : List (A × Nat)) :
    weighted (fun a => c * f a) outcomes = c * weighted f outcomes := by
  induction outcomes with
  | nil => simp [weighted]
  | cons entry rest ih =>
    obtain ⟨a, m⟩ := entry
    simp only [weighted, ih, Nat.mul_add]
    rw [Nat.mul_left_comm m c]

/-- A bad event exceeding a positive cutoff has weighted count at most
one quarter of total mass whenever its first moment is at most one
quarter of the cutoff. All inputs are finite with cleared denominators. -/
theorem quarter_tail {A : Type} (score : A → Nat) (cut : Nat) (hc : 0 < cut)
    (xs : List (A × Nat))
    (mean : 4 * weighted score xs ≤ cut * weighted (fun _ => 1) xs) :
    4 * weighted (fun x => flag (decide (cut < score x))) xs ≤ weighted (fun _ => 1) xs := by
  have pointwise (a : A) : cut * flag (decide (cut < score a)) ≤ score a := by
    by_cases h : cut < score a <;> simp [h, flag] <;> omega
  have tail := weighted_mono _ _ pointwise xs
  rw [weighted_scale] at tail
  have scaled := Nat.le_trans (Nat.mul_le_mul_left 4 tail) mean
  rw [Nat.mul_left_comm 4 cut] at scaled
  exact Nat.le_of_mul_le_mul_left scaled hc

/-- Two exceptional sets each occupying at most a quarter of the mass
leave at least half of the mass satisfying both requirements. -/
theorem half_joint_good {A : Type} (bad₁ bad₂ : A → Bool) (xs : List (A × Nat))
    (h₁ : 4 * weighted (fun x => flag (bad₁ x)) xs ≤ weighted (fun _ => 1) xs)
    (h₂ : 4 * weighted (fun x => flag (bad₂ x)) xs ≤ weighted (fun _ => 1) xs) :
    weighted (fun _ => 1) xs ≤ 2 * weighted (fun x => flag (!(bad₁ x || bad₂ x))) xs := by
  have cover : weighted (fun _ => 1) xs ≤ weighted (fun x => flag (bad₁ x)) xs +
      weighted (fun x => flag (bad₂ x)) xs +
      weighted (fun x => flag (!(bad₁ x || bad₂ x))) xs := by
    clear h₁ h₂
    induction xs with
    | nil => simp [weighted]
    | cons entry rest ih =>
      obtain ⟨a, m⟩ := entry
      cases e₁ : bad₁ a <;> cases e₂ : bad₂ a <;>
        simp only [weighted, e₁, e₂, flag, Bool.or_self, Bool.false_or,
          Bool.true_or, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Nat.mul_zero, Nat.mul_one] at * <;> omega
  omega

#print axioms mark_product
#print axioms twice_depth_le_power
#print axioms quarter_tail
#print axioms half_joint_good

end DecisionTreeLearning.XorDeadlines
