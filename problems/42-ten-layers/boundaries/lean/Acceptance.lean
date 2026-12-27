import Certified

open Boundary

example {n : Nat} (M N : Layer n) (s : Test n) (p : Solves M N s) :
    M.mate s.a = s.b ∨ N.uses s.k :=
  first_or_last M N s p

example {n : Nat} (M N : Layer n) (s t : Test n)
    (hs : Solves M N s) (ht : Solves M N t)
    (u : s.a = t.a) (v : s.b ≠ t.b) :
    N.uses s.k ∨ N.uses t.k :=
  conflict M N s t hs ht u v

example (M N : Layer 18)
    (simple : ∀ k, 3 ≤ k → k ≤ 14 → N.run (M.run (adjacent k)) = level k)
    (left : N.run (M.run lowEnd) = level 2)
    (right : N.run (M.run highEnd) = level 15) : False :=
  no_pair M N simple left right

example (ms : List (Layer 18)) (safe : ∀ m ∈ ms, FilterRow m) (M N : Layer 18) :
    ¬ (∀ x : Word 18, (∀ i, x i ≤ 1) →
        N.run (M.run (runPrefix ms x)) = level (zeros x)) :=
  no_two_after_filter ms safe M N

example {n : Nat} {I : Type} {S : I → Test n} (k : Nat)
    (p : Path S (.yes k) (.no k)) (q : Path S (.no k) (.yes k))
    (M N : Layer n) : ¬ ∀ u, Solves M N (S u) :=
  refute k p q M N

#print axioms Boundary.first_or_last
#print axioms Boundary.conflict
#print axioms Boundary.no_pair
#print axioms Boundary.no_two_after_filter
#print axioms Boundary.refute
#print axioms Boundary.closed
