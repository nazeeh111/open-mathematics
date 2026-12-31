import Density

open IntervalAvoidance

example (n : Nat) (hn : 257 ≤ n) :
    ∃ δ : Fin n → Fin 2 → Fin n,
      (∀ x y, ∃ w : List (Fin 2), w.foldl δ x = y) ∧
      (∃ u : List (Fin 2), ∃ y, ∀ x, u.foldl δ x = y) ∧
      ∃ q, (∀ w : List (Fin 2), (∀ x, w.foldl δ x ≠ q) →
          n^3 ≤ 64^2 * (w.length+n)^2 ∧ n^3 ≤ 1024^2 * w.length^2) ∧
        ∃ v : List (Fin 2), (∀ x, v.foldl δ x ≠ q) ∧ 64^2 * (v.length-n)^2 ≤ n^3 :=
  tight_family n hn

#print axioms IntervalAvoidance.Layout.interval
#print axioms IntervalAvoidance.Layout.lower_sharp
#print axioms IntervalAvoidance.Layout.connected
#print axioms IntervalAvoidance.Layout.synchronizes
#print axioms IntervalAvoidance.Layout.upper
#print axioms IntervalAvoidance.Layout.length
#print axioms IntervalAvoidance.every_order
#print axioms IntervalAvoidance.tight_family
#print axioms IntervalAvoidance.density
