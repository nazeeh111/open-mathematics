import BitWitness

example (lo : Nat) (c : Nat → Nat) (bits : Nat → Bool) :
    ∃ x, lo ≤ x ∧ x < lo + 16 ∧
      ∀ i, i < 4 → (8 ≤ (2 ^ i * x + c i) % 16 ↔ bits i = true) :=
  BitWitness.control lo c bits

example (lo k : Nat) (hk : k < 4) (c : Nat → Nat) :
    ∃ x, lo ≤ x ∧ x < lo + 16 ∧
      (∀ j, j < k → 8 ≤ ((2 ^ j * x + c j) % 512) % 16) ∧
      ((2 ^ k * x + c k) % 512) % 16 < 8 :=
  BitWitness.earlierHighFinalLowMod512 lo k hk c

#print axioms BitWitness.control
#print axioms BitWitness.earlierHighFinalLow
#print axioms BitWitness.earlierHighFinalLowMod512
