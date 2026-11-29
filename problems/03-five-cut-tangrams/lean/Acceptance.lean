import Tree
namespace Tangrams

theorem four_letter_obstruction (w : List (Fin 4)) (hlen : w.length = 32) :
    ¬ Avoids w 5 := by
  exact node_0 0 1 2 3 (by intro x; omega) w hlen

theorem no_four_letter_infinite_avoider :
    ¬ ∃ w : Nat → Fin 4, InfiniteAvoids w 5 :=
  finite_obstruction four_letter_obstruction

theorem three_letter_obstruction (w : List (Fin 3)) (hlen : w.length = 32) :
    ¬ Avoids w 5 := by
  exact node_0 0 1 2 2 (by intro x; omega) w hlen

theorem no_three_letter_infinite_avoider :
    ¬ ∃ w : Nat → Fin 3, InfiniteAvoids w 5 :=
  finite_obstruction three_letter_obstruction

#print axioms four_letter_obstruction
#print axioms no_four_letter_infinite_avoider
end Tangrams
