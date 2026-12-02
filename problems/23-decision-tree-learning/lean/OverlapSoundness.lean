import Lean

namespace OverlapSoundness

def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

/-- Multiplying local likelihood-ratio inequalities gives a transcript
bound. Integer weights stand for probabilities in common denominators. -/
theorem productBound (weights : List (Nat × Nat × Nat))
    (localBound : ∀ w ∈ weights, w.1 ≤ w.2.1 * w.2.2) :
    product (weights.map Prod.fst) ≤
    product (weights.map (fun w => w.2.1)) * product (weights.map (fun w => w.2.2)) := by
  induction weights with
  | nil => simp [product]
  | cons w ws ih =>
    have head := localBound w (by simp)
    have tail := ih (fun v hv => localBound v (by simp [hv]))
    simp only [List.map_cons, product]
    calc
      _ ≤ _ := Nat.mul_le_mul head tail
      _ = _ := by ac_rfl

/-- Summing over an event preserves a common domination factor. -/
theorem eventBound (atoms : List (Nat × Nat)) (factor : Nat)
    (dominated : ∀ atom ∈ atoms, atom.1 ≤ factor * atom.2) :
    (atoms.map Prod.fst).sum ≤ factor * (atoms.map Prod.snd).sum := by
  induction atoms with
  | nil => simp
  | cons atom atoms ih =>
    have head := dominated atom (by simp)
    have tail := ih (fun x hx => dominated x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add head tail

end OverlapSoundness
