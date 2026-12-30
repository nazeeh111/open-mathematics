import Cycles
import Weighted
import Interleaved
import Sparse
import Selector
open Avoidance

example {n : Nat} (δ : Fin n → Fin 2 → Fin n)
    (sc : ∀ x y, ∃ w : List (Fin 2), w.foldl δ x = y)
    (sy : ∃ w : List (Fin 2), ∃ y, ∀ x, w.foldl δ x = y)
    (a : Fin 2) (C E : List (Fin n)) (hc : Circle δ a C) (he : Circle δ a E)
    (sep : ∀ x ∈ E, x ∉ C)
    (tails : ∀ x, (List.replicate n a).foldl δ x ∈ C ∨
      (List.replicate n a).foldl δ x ∈ E)
    (s : Nat) (root : n ≤ s*s) (q : Fin n) :
    ∃ w : List (Fin 2), w.length ≤ (7+18*s)*n ∧ ∀ x, w.foldl δ x ≠ q :=
  two_cycles δ sc sy a C E hc he sep tails s root q

#print axioms Avoidance.two_cycles
#print axioms Avoidance.Frame.upper
#print axioms Avoidance.adaptive
#print axioms Avoidance.discrepancy

#print axioms Avoidance.Law.upper
#print axioms Avoidance.rounded_strict
#print axioms Avoidance.Law.mixed_budget
#print axioms Avoidance.Law.output_bound
#print axioms Guarded.Selector.lower
#print axioms Guarded.Selector.connected
#print axioms Guarded.Selector.synchronizing
