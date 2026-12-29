import CutRoute

/-! Root a walk at the value of the upper cut at x. Each recursive call starts on the same side as x of every group that it can still cross. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {p x y : Nat} {l v w : List Nat}

/-- A list is consecutive in l. -/
def PieceOf (l v : List Nat) := ∃ a b, l=a++v++b

theorem PieceOf.left (u : PieceOf l (v++w)) : PieceOf l v := by
  obtain ⟨a,b,rfl⟩ := u
  exact ⟨a,w++b,by simp⟩

theorem PieceOf.right (u : PieceOf l (v++w)) : PieceOf l w := by
  obtain ⟨a,b,rfl⟩ := u
  exact ⟨a++v,b,by simp⟩

theorem PieceOf.tail (u : PieceOf l (i::v)) : PieceOf l v :=
  PieceOf.right (v:=[i]) u

structure RootWalk (r : Road) (x : Nat) (l : List Nat) (y : Nat) (v : List Nat) : Prop where
  piece : PieceOf l v
  steps : ∀ i, i∈v → r.Branch i
  follows : r.Follows r.Branch y v y
  side : ∀ p, r.Branch p → ∀ i, i∈v → r.Member p i →
    r.groupCut p x = r.groupCut p y

theorem RootWalk.rest (h : r.RootWalk x l y (i::v)) (d : r.EqualWind i (i+1)) :
    r.RootWalk x l y v := by
  exact ⟨h.piece.tail,fun k b => h.steps k (by simp [b]),
    Follows.left h.follows.2 (h.follows.1.trans d.all),
    fun p a k m => h.side p a k (by simp [m])⟩

/-- A return to the same group with no occurrence between the two
crossings. Its direction is fixed by the initial cut x. -/
structure ReturnPair (r : Road) (x : Nat) (l : List Nat) (p i j : Nat) : Prop where
  step : r.Branch p
  first : r.Member p i
  last : r.Member p j
  near : ∃ v, PieceOf l (i :: v ++ [j]) ∧ r.AvoidsGroup p v
  side : r.groupCut p x = r.groupCut p i

theorem RootWalk.parts (h : r.RootWalk x l y (i::(v++j::w))) (c : r.Core)
    (s : r.Branch p) (a : r.Member p i) (b : r.Member p j)
    (off : r.AvoidsGroup p v) :
    r.ReturnPair x l p i j ∧ r.RootWalk x l (i+1) v ∧ r.RootWalk x l y w := by
  have m := h.steps i (by simp)
  have n := h.steps j (by simp)
  have t : ∀ k, k∈v → r.Branch k := fun k u => h.steps k (by simp [u])
  obtain ⟨e,q⟩ := h.follows.excursion c s m.within n.within t a b off
  have f := Agrees.full h.follows.1
  have u : PieceOf l ((i::v++[j])++w) := by simpa using h.piece
  refine ⟨⟨s,a,b,⟨v,u.left,off⟩,(h.side p s i (by simp) a).trans (f.group c s)⟩,
    ⟨h.piece.tail.left,t,e,?_⟩,
    ⟨u.right,fun k z => h.steps k (by simp [z]),q,
      fun p s k m => h.side p s k (by simp [m])⟩⟩
  intro z r1 k l1 g
  have no : ¬r.Member z i := fun j1 => off k l1 (j1.propagate g a c r1 s m.within (t k l1).within)
  exact (h.side z r1 k (by simp [l1]) g).trans
    ((f.group c r1).trans (c.member_fixed r1 m.within no))

#print axioms RootWalk.parts

end Morgan.Bank.Road
