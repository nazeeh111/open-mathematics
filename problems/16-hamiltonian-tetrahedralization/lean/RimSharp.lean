import Std

/-!
The three boundary obstructions in the sharpness section of rim-paths.tex.
Red labels are unchanged. Green tips are numbered from 10, in order.
The owner triangles come first in the stated order of marked gaps,
then the shoulders in side order, then the inner triangles.
The calculation is an exhaustive simple-path search. Its correctness
is expressed using permutation of the entire list of triangle indices.
-/

namespace RimSharp

set_option maxHeartbeats 0
set_option maxRecDepth 30000

abbrev Disk := List (List Nat)
abbrev Graph := List (List Nat)

def vertices (g : Graph) := List.range g.length

def graph (d : Disk) : Graph :=
  d.map fun t => (List.range d.length).filter fun j =>
    (t.filter fun u => (d[j]?.getD []).contains u).length == 2

def near (g : Graph) (s : Nat) := g[s]?.getD []

def walk (g : Graph) (s t : Nat) : List Nat → Prop
  | [] => s = t
  | u :: l => u ∈ near g s ∧ walk g u t l

/-- A spanning path is a walk whose full vertex list is a permutation
of the vertex set, in which each triangle index occurs just once. -/
def spanning (g : Graph) (s t : Nat) : Prop :=
  ∃ l, (s :: l).Perm (vertices g) ∧ walk g s t l

def extend (g : Graph) : Nat → Nat → List Nat → List Nat
  | 0, s, _ => [s]
  | n+1, s, left =>
    (near g s).flatMap fun u =>
      if u ∈ left then extend g n u (left.erase u) else []

theorem first {l : List Nat} {u : Nat} {tail : List Nat} :
    (u :: tail).Perm l ↔ u ∈ l ∧ tail.Perm (l.erase u) := by
  constructor
  · intro p
    have h := p.mem_iff.mp (List.mem_cons_self)
    exact ⟨h, (List.perm_cons u).mp (p.trans (List.perm_cons_erase h))⟩
  · rintro ⟨h,p⟩
    exact (List.Perm.cons u p).trans (List.perm_cons_erase h).symm

theorem extend_spec {g : Graph} {s t : Nat} {left : List Nat} {n : Nat}
    (h : left.length = n) :
    t ∈ extend g n s left ↔ ∃ l, l.Perm left ∧ walk g s t l := by
  induction n generalizing s left with
  | zero =>
    have hl : left = [] := List.length_eq_zero_iff.mp h
    subst left
    simp [extend, walk, eq_comm]
  | succ n ih =>
    rw [extend, List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, ht⟩
      by_cases live : u ∈ left
      · rw [if_pos live] at ht
        have len : (left.erase u).length = n := by
          rw [List.length_erase_of_mem live, h]
          rfl
        obtain ⟨l,perm,path⟩ := (ih len).mp ht
        exact ⟨u :: l, first.mpr ⟨live,perm⟩, hu, path⟩
      · simp [live] at ht
    · rintro ⟨l,perm,path⟩
      cases l with
      | nil => have := perm.length_eq; simp [h] at this
      | cons u tail =>
        obtain ⟨live,short⟩ := first.mp perm
        obtain ⟨hu,w⟩ := path
        refine ⟨u, hu, ?_⟩
        rw [if_pos live]
        have len : (left.erase u).length = n := by
          rw [List.length_erase_of_mem live, h]
          rfl
        exact (ih len).mpr ⟨tail,short,w⟩

def finish (g : Graph) (s : Nat) : List Nat :=
  if s ∈ vertices g then
    let left := (vertices g).erase s
    extend g left.length s left
  else []

theorem correct {g : Graph} {s t : Nat} :
    t ∈ finish g s ↔ spanning g s t := by
  unfold finish spanning
  split
  · rename_i h
    rw [extend_spec rfl]
    simp [first, h]
  · rename_i h
    simp [first, h]

def reachable (g : Graph) (marks : List Nat) (s : Nat) :=
  marks.filter fun t => (finish g s).contains t

theorem reachable_spec {g : Graph} {marks : List Nat} {s t : Nat} :
    t ∈ reachable g marks s ↔ t ∈ marks ∧ spanning g s t := by
  simp [reachable, correct]

def disk4 : Disk := [
    [0,13,10],
    [1,10,11],
    [2,11,12],
    [3,12,13],
    [0,1,10],
    [1,2,11],
    [2,3,12],
    [3,4,13],
    [4,0,13],
    [2,3,4],
    [1,2,4],
    [0,1,4]]

private def g4 : Graph := [
    [4,8],
    [4,5],
    [5,6],
    [6,7],
    [0,1,11],
    [1,2,10],
    [2,3,9],
    [3,8,9],
    [0,7,11],
    [6,7,10],
    [5,9,11],
    [4,8,10]]

private theorem dual4 : graph disk4 = g4 := by decide +kernel

/-- The rows and columns are indexed by the marked gaps in their listed order. -/
theorem pairs4 :
    (List.range 4).map (reachable (graph disk4) (List.range 4)) =
    [[2,3],[3],[0],[0,1]] := by
  rw [dual4]
  decide +kernel

def disk5 : Disk := [
    [0,14,10],
    [2,10,11],
    [3,11,12],
    [4,12,13],
    [5,13,14],
    [0,1,10],
    [1,2,10],
    [2,3,11],
    [3,4,12],
    [4,5,13],
    [5,6,14],
    [6,0,14],
    [2,3,4],
    [4,5,6],
    [2,4,6],
    [1,2,6],
    [0,1,6]]

private def g5 : Graph := [
    [5,11],
    [6,7],
    [7,8],
    [8,9],
    [9,10],
    [0,6,16],
    [1,5,15],
    [1,2,12],
    [2,3,12],
    [3,4,13],
    [4,11,13],
    [0,10,16],
    [7,8,14],
    [9,10,14],
    [12,13,15],
    [6,14,16],
    [5,11,15]]

private theorem dual5 : graph disk5 = g5 := by decide +kernel

/-- The rows and columns are indexed by the marked gaps in their listed order. -/
theorem pairs5 :
    (List.range 5).map (reachable (graph disk5) (List.range 5)) =
    [[],[2,3,4],[1,3,4],[1,2,4],[1,2,3]] := by
  rw [dual5]
  decide +kernel

def disk6 : Disk := [
    [0,15,10],
    [1,10,11],
    [2,11,12],
    [3,12,13],
    [4,13,14],
    [5,14,15],
    [0,1,10],
    [1,2,11],
    [2,3,12],
    [3,4,13],
    [4,5,14],
    [5,0,15],
    [1,2,3],
    [3,4,5],
    [1,3,5],
    [0,1,5]]

private def g6 : Graph := [
    [6,11],
    [6,7],
    [7,8],
    [8,9],
    [9,10],
    [10,11],
    [0,1,15],
    [1,2,12],
    [2,3,12],
    [3,4,13],
    [4,5,13],
    [0,5,15],
    [7,8,14],
    [9,10,14],
    [12,13,15],
    [6,11,14]]

private theorem dual6 : graph disk6 = g6 := by decide +kernel

private theorem census6 :
    (vertices g6).all (fun i => (finish g6 i).isEmpty) = true := by
  decide +kernel

/-- The six-marker disk has no spanning path for any endpoints. -/
theorem impossible6 (s t : Nat) : ¬ spanning (graph disk6) s t := by
  rw [dual6]
  intro path
  obtain ⟨l,perm,w⟩ := path
  have h := (first.mp perm).1
  have bad := List.all_eq_true.mp census6 s h
  have e : finish g6 s = [] := by simpa using bad
  have u : t ∈ finish g6 s := correct.mpr ⟨l,perm,w⟩
  simp [e] at u

#print axioms correct
#print axioms reachable_spec
#print axioms pairs4
#print axioms pairs5
#print axioms impossible6
end RimSharp
