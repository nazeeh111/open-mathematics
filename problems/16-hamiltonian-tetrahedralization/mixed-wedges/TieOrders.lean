import Std

/-!
An exact order obstruction for the ten-site example. Use the label order
p,x,y,z,a,c,d,b,e,f = 0,1,2,3,4,5,6,7,8,9. In the five-cell region at x
the two contacts are pzc and pya. Each cell is listed in increasing order.
The geometry and completeness of the four filling lists are outside this
file. The search is proved to reject no valid order on any list.
-/
namespace TieOrders

abbrev Cell := List Nat
abbrev Inventory := List Cell
def firstFace : Cell := [0,3,5]
def lastFace : Cell := [0,2,4]

def shared (s t : Cell) : Bool := (s.filter (fun i => t.contains i)).length == 3

section Search

variable {A : Type} (edge : A → A → Bool)

def walkTo (finish : A) : A → List A → Bool
  | a, [] => edge finish a
  | a, b :: t => edge a b && walkTo finish b t

variable [DecidableEq A]

def remove (a : A) : List A → List A
  | [] => []
  | b :: t => if b = a then t else b :: remove a t

def search (finish : A) : Nat → A → List A → Bool
  | 0, a, _ => edge finish a
  | n+1, a, pool => pool.any (fun b => edge a b && search finish n b (remove b pool))

private theorem expose {a : A} {s : List A} (member : a ∈ s) :
    s.Perm (a :: remove a s) := by
  induction s with
  | nil => contradiction
  | cons b t ih =>
    by_cases h : b = a
    · subst b
      rw [remove, if_pos rfl]
    · rw [remove, if_neg h]
      have rest : a ∈ t := (List.mem_cons.mp member).resolve_left (Ne.symm h)
      exact ((ih rest).cons b).trans (.swap _ _ _)

theorem complete (finish : A) {n : Nat} {a : A} {pool order : List A}
    (same : order.Perm pool) (size : order.length = n)
    (walk : walkTo edge finish a order = true) : search edge finish n a pool = true := by
  induction n generalizing pool order a with
  | zero =>
    cases order with
    | nil => exact walk
    | cons b t => simp at size
  | succ n ih =>
    cases order with
    | nil => simp at size
    | cons b t =>
      have subset : b ∈ pool := same.mem_iff.mp (by simp)
      have next : t.Perm (remove b pool) :=
        (same.trans (expose subset)).cons_inv
      have trace := Bool.and_eq_true _ _ |>.mp walk
      exact List.any_eq_true.mpr ⟨b, subset, Bool.and_eq_true _ _ |>.mpr
        ⟨trace.1, ih next (Nat.succ.inj size) trace.2⟩⟩

end Search

def fillings : List Inventory := [
  [[0,2,4,6], [1,2,4,6], [0,3,5,6], [1,3,5,6], [0,2,3,6], [1,2,3,6]],
  [[0,1,4,6], [0,1,2,4], [0,3,5,6], [1,3,5,6], [0,1,3,6], [0,1,2,3]],
  [[0,3,4,6], [1,3,4,6], [0,2,3,4], [1,2,3,4], [0,3,5,6], [1,3,5,6]],
  [[0,1,4,6], [0,1,2,4], [0,1,5,6], [0,1,3,5], [0,1,2,3]] ]

abbrev valid (pool : Inventory) :=
  (∀ c ∈ pool, c.length = 4 ∧ c.Pairwise (· < ·) ∧ ∀ i ∈ c, i < 10) ∧ pool.Nodup

theorem allCells : ∀ f ∈ fillings, valid f := by decide +kernel

set_option maxHeartbeats 2000000

private theorem failed : ∀ f ∈ fillings,
    search shared lastFace f.length firstFace f = false := by decide +kernel

theorem obstruction {f order : Inventory} (listed : f ∈ fillings)
    (same : order.Perm f) : walkTo shared lastFace firstFace order = false := by
  apply (Bool.not_eq_true _).mp
  intro h
  have yes := complete shared lastFace same same.length_eq h
  rw [failed f listed] at yes
  contradiction

/-- Change the diagonal on the facet pacd, replace the region at x, and
    follow it by the untouched cones over yae, yeb, yzb, zbf and zfc. -/
def interval : Inventory := [
  [0,3,4,5], [3,4,5,6], [1,3,5,6], [1,3,4,6], [1,2,3,4], [0,2,3,4] ]
def outside : Inventory := [
  [0,2,4,8], [0,2,7,8], [0,2,3,7], [0,3,7,9], [0,3,5,9] ]
def cycle := interval ++ outside

theorem restored :
    valid cycle ∧ cycle.length = 11 ∧
    walkTo shared lastFace firstFace interval = true ∧
    walkTo shared firstFace lastFace outside = true ∧
    walkTo shared [0,3,4,5] [0,3,4,5] cycle.tail = true := by decide +kernel

end TieOrders

#print axioms TieOrders.complete
#print axioms TieOrders.allCells
#print axioms TieOrders.obstruction
#print axioms TieOrders.restored
