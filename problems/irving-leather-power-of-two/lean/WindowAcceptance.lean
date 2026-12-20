import ChainWindows
import Episodes
import NestedBounds
import WindowFinish
import WindowPrices

/-! Independent application checks on the signatures used in the paper. -/
namespace IrvingLeather.WindowAcceptance

open Finset ChainWindows WindowPrices

example {α : Type} [PartialOrder α] [Fintype α] (c : ℕ → α) (hc : Monotone c)
    (z : ℕ → ℕ → ℕ) (hz : soundRows c 6 z) (a b : ℕ) :
    z a b ≤ #(L c a (b + 6)) :=
  lower c hc hz a b

example (l : List ℕ) (n : l.length = 16) (h : l.sum = 2) :
    (l.map general).sum ≤ 3014 ∧
    47652529483099346176 ≤ (l.map (f119 general)).sum :=
  bound119 l n h

/-- The row minimum and the size bound are both attained by this
list. The list is not asserted to be extremal for an actual profile. -/
theorem extremal_list :
    let l := [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    l.length = 16 ∧ l.sum = 2 ∧ (l.map general).sum = 3014 ∧
    (l.map (f119 general)).sum = 47652529483099346176 := by decide

example (r a b x y u v c g : ℕ)
    (a1 : 2*a+r ≤ (2*r+1)*u+3*r*r)
    (a2 : 2*b+r ≤ (2*r+1)*v+3*r*r)
    (limit : u+v ≤ 2*g) (l : x ≤ c+a) (h : y ≤ c+b) :
    x+y+r ≤ 2*c+3*r*r+(2*r+1)*g :=
  NestedBounds.two_sides r a b x y u v c g a1 a2 limit l h

example (u v : ℕ) (p : 4*u+845 ≤ 84*119+3014)
    (t : 3003*(10^17*v+47652529483099346176) ≤ 8743085448301759684397152) :
    u ≤ 3041 ∧ v ≤ 28637 :=
  WindowFinish.row119 u v p t

theorem final_charge : GateArithmetic.charge 119 3041 28637 1583 = 434560 := by decide

#print axioms extremal_list
#print axioms final_charge
#print axioms WindowPrices.bound119
#print axioms Episodes.general
#print axioms NestedBounds.opposite
#print axioms ChainWindows.lower
#print axioms WindowFinish.terminal
end IrvingLeather.WindowAcceptance
