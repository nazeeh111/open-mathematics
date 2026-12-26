import Prophet58.AffinePricing

/-! A cutoff that retains the factor 1 - C/K in the tail test.
Each board covers a closed interval of capacities at a single
rejection budget. This checker uses only natural arithmetic. -/
namespace Prophet58.Affine.Grid

def weightedTail (K M q z : ℕ) : Bool :=
  let a := den (K-1) M
  let b := filled (K-1) q M
  decide (q ≤ P) && decide (z ≤ K*S) &&
    decide (M*K*S*a+M*z*b ≤ K*z*a+M*z*a+M*K*S*b)

def accepts (M l K h d z : ℕ) (u : Data) : Bool :=
  decide (4 ≤ l) && margin l M h &&
  decide ((400*d)^2*(l+M) ≤ l*M*S^2) && decide (z < h+d) &&
  weightedTail K M u.q z &&
  decide (u.n+1=M) && decide (u.root ≤ h) && u.certificate

def Block (M i j : ℕ) : Prop :=
  ∀ k, i ≤ k → k ≤ j → ∃ l K h d z u,
    l ≤ k ∧ k ≤ K ∧ accepts M l K h d z u = true

theorem interval {M i j h d z : ℕ} {u : Data}
    (ok : accepts M i j h d z u = true) : Block M i j :=
  fun _ hl hu => ⟨i,j,h,d,z,u,hl,hu,ok⟩

theorem append_block {M l i K : ℕ} (a : Block M l i) (b : Block M (i+1) K) :
    Block M l K := by
  intro k hl hu
  rcases le_or_gt k i with h|h
  · exact a k hl h
  · exact b k h hu

end Prophet58.Affine.Grid
