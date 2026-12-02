import Lean

namespace DecisionTreeLearning.DiagonalPanels

/-- Even with no free address bits, the possible-selector count dominates
twice the number of free address bits. -/
theorem twiceLePowTwo (t : Nat) : 2 * t ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    cases t with
    | zero => decide
    | succ k =>
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- In a leaf of depth at most the total address width, the number of queried
data bits is at most the number of free address bits. Among the possible
selectors, at least half select data bits that are still unqueried. -/
theorem shallowUnresolved (addressWidth fixedAddress fixedData resolved : Nat)
    (shallow : fixedAddress + fixedData ≤ addressWidth)
    (resolvedBound : resolved ≤ fixedData) :
    2 ^ (addressWidth - fixedAddress) ≤
      2 * (2 ^ (addressWidth - fixedAddress) - resolved) := by
  have budget : resolved ≤ addressWidth - fixedAddress := by omega
  have exponential := twiceLePowTwo (addressWidth - fixedAddress)
  omega

/-- Count completions of a shallow restriction in equal-size selector
fibers, each of size `2 * halfFiber`. Each unresolved selector forces
exactly `halfFiber` errors for a fixed binary leaf label. -/
theorem shallowError (addressWidth fixedAddress fixedData resolved halfFiber errors : Nat)
    (shallow : fixedAddress + fixedData ≤ addressWidth)
    (resolvedBound : resolved ≤ fixedData)
    (unresolvedErrors : (2 ^ (addressWidth - fixedAddress) - resolved) * halfFiber ≤ errors) :
    2 ^ (addressWidth - fixedAddress) * (2 * halfFiber) ≤ 4 * errors := by
  have unresolved := shallowUnresolved addressWidth fixedAddress fixedData resolved
    shallow resolvedBound
  calc
    _ ≤ (2 * (2 ^ (addressWidth - fixedAddress) - resolved)) * (2 * halfFiber) :=
      Nat.mul_le_mul_right _ unresolved
    _ = 4 * ((2 ^ (addressWidth - fixedAddress) - resolved) * halfFiber) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (2 ^ (addressWidth - fixedAddress) - resolved) 2 halfFiber]
      rw [← Nat.mul_assoc]
    _ ≤ 4 * errors := Nat.mul_le_mul_left _ unresolvedErrors

/-- A restriction deeper than the address width has uniform mass at most
`1 / (2 * N)`, where `N = 2 ^ addressWidth`. Its completion count is
measured out of all `2 ^ ambient` assignments. -/
theorem deepLeafMass (ambient addressWidth depth : Nat)
    (deep : addressWidth < depth) (validDepth : depth ≤ ambient) :
    (2 * 2 ^ addressWidth) * 2 ^ (ambient - depth) ≤ 2 ^ ambient := by
  rw [Nat.mul_comm 2 (2 ^ addressWidth), ← Nat.pow_succ, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

private theorem sumShallow (leaves : List (Nat × Nat))
    (localBound : ∀ cell ∈ leaves, cell.1 ≤ 4 * cell.2) :
    (leaves.map Prod.fst).sum ≤ 4 * (leaves.map Prod.snd).sum := by
  induction leaves with
  | nil => simp
  | cons cell cells ih =>
    have head := localBound cell (by simp)
    have tail := ih (fun other hm => localBound other (by simp [hm]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add head tail

private theorem sumDeep (leaves : List Nat) (factor scale : Nat)
    (localBound : ∀ mass ∈ leaves, factor * mass ≤ scale) :
    factor * leaves.sum ≤ leaves.length * scale := by
  induction leaves with
  | nil => simp
  | cons mass leaves ih =>
    have head := localBound mass (by simp)
    have tail := ih (fun other hm => localBound other (by simp [hm]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    rw [Nat.add_comm (leaves.length * scale)]
    exact Nat.add_le_add head tail

/-- Sum the shallow error bounds and the deep mass bounds. `scale` is the
total assignment count. With `factor = 2 * N` and positive `scale`, this
is `errors / scale ≥ (1 - size / (2 * N)) / 4` after clearing denominators.
Shallow pairs record mass and errors, and deep cells record only mass. -/
theorem aggregateAddressError (factor scale size errors : Nat)
    (shallowLeaves : List (Nat × Nat)) (deepLeaves : List Nat)
    (coverage : scale = (shallowLeaves.map Prod.fst).sum + deepLeaves.sum)
    (shallowBound : ∀ cell ∈ shallowLeaves, cell.1 ≤ 4 * cell.2)
    (deepBound : ∀ mass ∈ deepLeaves, factor * mass ≤ scale)
    (errorAccounting : (shallowLeaves.map Prod.snd).sum ≤ errors)
    (sizeBound : deepLeaves.length ≤ size) :
    factor * scale ≤ 4 * (factor * errors) + size * scale := by
  have shallowErr := Nat.le_trans (sumShallow shallowLeaves shallowBound)
    (Nat.mul_le_mul_left 4 errorAccounting)
  have shallowMass := Nat.mul_le_mul_left factor shallowErr
  rw [Nat.mul_left_comm factor 4 errors] at shallowMass
  have deepMass := Nat.le_trans (sumDeep deepLeaves factor scale deepBound)
    (Nat.mul_le_mul_right scale sizeBound)
  rw [coverage, Nat.mul_add]
  exact Nat.add_le_add shallowMass (by
    rw [← coverage]
    exact deepMass)

end DecisionTreeLearning.DiagonalPanels
