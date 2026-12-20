import Prophet58.GateComplete

/-! The cutoff supremum and the bound for marked trees at both budgets. -/
namespace Prophet58.Gate
noncomputable section

theorem direct_cutoff (k m : ℕ) {cap : ℝ} (hp : 0 < cap) (hu : cap < 1) :
    let scores := {z : ℝ | Pay m cap k (m+2) ((m:ℝ)+2) z}
    scores.Nonempty ∧
      sSup scores ≤ k * ((k:ℝ)^k * Real.exp (-(k:ℝ)) / (k.factorial:ℝ)) :=
  finite_bound k m hp.le hu.le

theorem direct_tree {m k : ℕ} {cap : ℝ} {t : Tree}
    (fit : Fits k (m+2) t)
    (valid : Valid ((m:ℝ)+2) cap (feedback m) (m+2) ((m:ℝ)+2) t) :
    cost ((m:ℝ)+2) t ≤ k * ((k:ℝ)^k * Real.exp (-(k:ℝ)) / (k.factorial:ℝ)) :=
  poisson_bound fit valid

end
end Prophet58.Gate

#check Prophet58.Gate.direct_cutoff
#check Prophet58.Gate.direct_tree
#check Prophet58.Gate.envelope
#check Prophet58.Gate.finite_bound

#print axioms Prophet58.Gate.direct_cutoff
#print axioms Prophet58.Gate.direct_tree
#print axioms Prophet58.Gate.atom_step
#print axioms Prophet58.Gate.atom_nonneg
#print axioms Prophet58.Gate.atom_deriv
#print axioms Prophet58.Gate.below_deriv
#print axioms Prophet58.Gate.left_deriv
#print axioms Prophet58.Gate.below_anti
#print axioms Prophet58.Gate.below_zero
#print axioms Prophet58.Gate.below_range
#print axioms Prophet58.Gate.left_formula
#print axioms Prophet58.Gate.left_zero
#print axioms Prophet58.Gate.left_pos
#print axioms Prophet58.Gate.left_tangent
#print axioms Prophet58.Gate.value_nonneg
#print axioms Prophet58.Gate.value_ge
#print axioms Prophet58.Gate.tangent
#print axioms Prophet58.Gate.adjacent
#print axioms Prophet58.Gate.increase
#print axioms Prophet58.Gate.move
#print axioms Prophet58.Gate.envelope
#print axioms Prophet58.Gate.at_root
#print axioms Prophet58.Gate.step
#print axioms Prophet58.Gate.cost_bound
#print axioms Prophet58.Gate.poisson_bound
#print axioms Prophet58.Gate.pay_bound
#print axioms Prophet58.Gate.pay_exists
#print axioms Prophet58.Gate.finite_bound
