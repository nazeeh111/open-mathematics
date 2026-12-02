import Lean

namespace PriorityWitness

/-- If all k pin counts exceed b, their sum reaches k * (b+1). -/
private theorem sumLower (xs : List Nat) (a : Nat) (h : ∀ x ∈ xs, a ≤ x) :
    xs.length * a ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (by simp [hy]))
    have head := h x (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem lightBlock (counts : List Nat) (b : Nat)
    (shallow : counts.sum < counts.length * (b+1)) :
    ∃ x ∈ counts, x ≤ b := by
  apply Classical.byContradiction
  intro h
  have lower := sumLower counts (b+1) (by
    intro x hx
    by_cases small : x ≤ b
    · exact False.elim (h ⟨x,hx,small⟩)
    · omega)
  omega

/-- Each pair is (negative-label completions, prediction errors) in one
shallow cell. The deep term counts the remaining negative completions. -/
theorem massAccounting (cells : List (Nat × Nat)) (q deep : Nat)
    (localBound : ∀ p ∈ cells, p.1 ≤ q * p.2) :
    (cells.map Prod.fst).sum + deep ≤ q * (cells.map Prod.snd).sum + deep := by
  induction cells with
  | nil => simp
  | cons p ps ih =>
    have tail := ih (fun v hv => localBound v (by simp [hv]))
    have head := localBound p (by simp)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

end PriorityWitness
