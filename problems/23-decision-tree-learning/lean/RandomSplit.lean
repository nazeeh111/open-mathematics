import Lean

namespace RandomSplit

/-- For integer probability weights, summing the cross-comparisons of
every gate bit with every available payload bit charges the gate mass
to the payload mass with their respective cardinalities. -/
private theorem repeatBound (xs : List Nat) (a : Nat) (h : ∀ x ∈ xs, a ≤ x) :
    xs.length * a ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (by simp [hy]))
    have head := h x (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem openingCharge (gate payload : List Nat)
    (rank : ∀ x ∈ gate, ∀ y ∈ payload, x ≤ y) :
    payload.length * gate.sum ≤ gate.length * payload.sum := by
  induction gate with
  | nil => simp
  | cons x xs ih =>
    have head := repeatBound payload x (rank x (by simp))
    have tail := ih (fun v hv => rank v (by simp [hv]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

end RandomSplit
