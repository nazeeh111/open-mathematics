import ChangingPage
open ChangingPage

example (p q : Move) (u v old new : Word) :
    change p q u v (atom old) new =
      if step p old = some v ∧ step q u = some new then 1 else 0 :=
  switchWeight p q u v old new

example (x y : Nat) (f : Weight) (w : Word) :
    move (.pop x) (move (.push y) f) w = if x = y then f w else 0 :=
  quotient x y f w

example : change (.push 4) (.pop 3) [3,2] [4,5] (atom [5]) [2] = 1 := by decide
example : change (.push 4) (.pop 3) [8,2] [4,5] (atom [5]) [2] = 0 := by decide

#print axioms ChangingPage.reversible
#print axioms ChangingPage.switch
#print axioms ChangingPage.fromOne
#print axioms ChangingPage.linear
#print axioms ChangingPage.quotient
#print axioms ChangingPage.switchWeight
#print axioms ChangingPage.splice
