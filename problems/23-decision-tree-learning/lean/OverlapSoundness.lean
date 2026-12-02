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

namespace OverlapSoundness

/-- On each sample, survival is guaranteed unless the selector was invalid,
disagreed with the tree, or returned a deleted witness. -/
theorem deletionCount {α : Type} (samples : List α)
    (abstains invalid disagrees deleted : α → Bool)
    (cause : ∀ x ∈ samples, abstains x = true →
      invalid x = true ∨ disagrees x = true ∨ deleted x = true) :
    samples.countP abstains ≤ samples.countP invalid +
      samples.countP disagrees + samples.countP deleted := by
  induction samples with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => cause y (by simp [hy]))
    have head := cause x (by simp)
    cases ha : abstains x <;> cases hi : invalid x <;>
      cases hs : disagrees x <;> cases hd : deleted x <;>
      simp_all [List.countP_cons] <;> omega

end OverlapSoundness

namespace OverlapSoundness

/-- Apply on a finite joint sample of (X,X') with the three label
functions B(X), B(X') and T(X'). Product-uniform sampling and the
identification with frozen trees are established in the paper. -/
theorem freezingCount {α : Type} (pairs : List α) (b bResampled tResampled : α → Bool) :
    pairs.countP (fun z => b z != tResampled z) ≤
      pairs.countP (fun z => b z != bResampled z) +
      pairs.countP (fun z => bResampled z != tResampled z) := by
  induction pairs with
  | nil => simp
  | cons z zs ih =>
    cases h : b z <;> cases h' : bResampled z <;> cases ht : tResampled z <;>
      simp [List.countP_cons, h, h', ht] at * <;> omega

end OverlapSoundness
