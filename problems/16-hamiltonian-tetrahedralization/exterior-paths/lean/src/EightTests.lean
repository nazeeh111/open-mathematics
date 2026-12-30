import EightGluing

/-!
# Sharpness of the contact inequality, and deletion witnesses

One fixed six-cell list meets every elementary face-incidence test.
Its nine slots attain the general upper bound. Deleting any one of
the six exterior vertices gives a spanning path of the actual graph,
using only triangular adjacencies between consecutive core cells.
-/

namespace EightPoints.Tests
open ExteriorPath

abbrev V := Node Tet Mark

def a : Tet := (0,1,2,3)
def b : Tet := (1,2,3,5)
def c : Tet := (1,2,4,7)
def d : Tet := (1,2,5,7)
def e : Tet := (2,3,5,7)
def f : Tet := (2,3,6,7)

def witness : List Tet := [a,b,c,d,e,f]

def A : V := .core a
def B : V := .core b
def C : V := .core c
def D : V := .core d
def E : V := .core e
def F : V := .core f

def j (i : Nat) : V := .ext (marks.getD i ((0,0,0),(0,0,0)))

def deletions : List (Mark × List V) := [
  (((0,1,2),(1,2,4)), [B,j 1,A,j 2,F,j 5,E,D,j 3,C,j 4]),
  (((0,1,3),(1,3,5)), [j 0,A,j 2,F,j 5,E,B,D,j 3,C,j 4]),
  (((0,2,3),(2,3,6)), [B,j 1,A,j 0,C,j 3,D,E,j 5,F,j 4]),
  (((1,4,7),(1,5,7)), [j 0,C,j 4,F,j 2,A,j 1,B,D,E,j 5]),
  (((2,4,7),(2,6,7)), [B,j 1,A,j 2,F,j 5,E,D,j 3,C,j 0]),
  (((3,5,7),(3,6,7)), [j 0,A,j 2,F,j 4,C,j 3,D,E,B,j 1])]

def step : V → V → Bool
  | .core x, .core y => x != y && faces.any fun t => owns x t && owns y t
  | .ext m, .core t => touches t m
  | .core t, .ext m => touches t m
  | .ext _, .ext _ => false

def path : List V → Bool
  | [] => true
  | [_] => true
  | x::y::xs => step x y && path (y::xs)

theorem step_ok (x y : V) (ok : step x y = true) : adjacency x y := by
  cases x with
  | core t =>
    cases y with
    | core u =>
      simp only [step,Bool.and_eq_true,bne_iff_ne,List.any_eq_true] at ok
      exact ok
    | ext _ => exact ok
  | ext m =>
    cases y with
    | core _ => exact ok
    | ext _ => cases ok

theorem path_ok (xs : List V) (ok : path xs = true) : Walk adjacency xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b xs =>
      rw [path,Bool.and_eq_true] at ok
      exact ⟨step_ok _ _ ok.1,ih ok.2⟩

def checks (m : Mark) (xs : List V) : Bool :=
  decide (xs.Perm (allNodes witness (marks.erase m))) && decide xs.Nodup && path xs

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem checks_pass : deletions.all (fun v => checks v.1 v.2) = true := by decide

theorem sorted : ∀ t ∈ witness, Sorted t := by unfold Sorted; decide

theorem regular : Regular witness := by unfold Regular; decide

theorem attainable : Balanced witness ∧ total slots witness = 9 ∧
    ¬ Hamilton adjacency (allNodes witness marks) := by
  have law := regular.balance sorted
  exact ⟨law,by decide,no_path law⟩

theorem each_deletion (m : Mark) (mem : m ∈ marks) :
    Hamilton adjacency (allNodes witness (marks.erase m)) := by
  have ids : deletions.map Prod.fst = marks := rfl
  rw [← ids] at mem
  obtain ⟨⟨u,xs⟩,hit,eq⟩ := List.mem_map.mp mem
  change u = m at eq
  subst u
  have test : checks m xs = true := List.all_eq_true.mp checks_pass _ hit
  unfold checks at test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨xs,test.1.1,test.1.2,path_ok xs test.2⟩

#print axioms regular
#print axioms attainable
#print axioms checks_pass
#print axioms each_deletion

end EightPoints.Tests
