import ContactBound

/-!
# The integral eight-vertex configuration

Labels are 0 to 7. A triangular face and a tetrahedron are written in
increasing order. For a face abc and fourth vertex d, the incidence sign is
the sign of det(b-a,c-a,d-a). The required sum across any internal triangle
is zero, including triangles absent from the filling. A hull triangle has
the sign of the inward halfspace.

These are necessary oriented incidence conditions, with no assumption
of a particular set of fillings, maximality, regularity or compatibility.
-/

namespace EightPoints
open ExteriorPath

abbrev Point := Int × Int × Int
abbrev Face := Nat × Nat × Nat
abbrev Tet := Nat × Nat × Nat × Nat
abbrev Mark := Face × Face

def points : List Point :=
  [(2,2,-1),(5,0,0),(0,5,0),(0,0,0),(3,2,1),(3,-1,2),(-1,1,2),(0,0,5)]

def point (i : Nat) : Point := points.getD i (0,0,0)

def det (p q r s : Point) : Int :=
  let a := q.1 - p.1
  let b := q.2.1 - p.2.1
  let c := q.2.2 - p.2.2
  let d := r.1 - p.1
  let e := r.2.1 - p.2.1
  let f := r.2.2 - p.2.2
  let g := s.1 - p.1
  let h := s.2.1 - p.2.1
  let i := s.2.2 - p.2.2
  a * (e*i-f*h) + b * (f*g-d*i) + c * (d*h-e*g)

def side (f : Face) (v : Nat) : Int :=
  det (point f.1) (point f.2.1) (point f.2.2) (point v)

def volume (t : Tet) : Int :=
  side (t.1,t.2.1,t.2.2.1) t.2.2.2

/-- List each sorted 4-subset exactly once by choosing the largest
vertex first and then descending through smaller labels. -/
def cells : List Tet :=
  (List.range 8).flatMap fun d =>
    (List.range d).flatMap fun c =>
      (List.range c).flatMap fun b =>
        (List.range b).map fun a => (a,b,c,d)

def Sorted (t : Tet) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧ t.2.2.2 < 8

theorem sorted_mem {t : Tet} (h : Sorted t) : t ∈ cells := by
  obtain ⟨a,b,c,d⟩ := t
  exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr h.2.2.2,List.mem_flatMap.mpr
    ⟨c,List.mem_range.mpr h.2.2.1,List.mem_flatMap.mpr
      ⟨b,List.mem_range.mpr h.2.1,List.mem_map.mpr ⟨a,List.mem_range.mpr h.1,rfl⟩⟩⟩⟩

def faces : List Face :=
  (List.range 8).flatMap fun c =>
    (List.range c).flatMap fun b =>
      (List.range b).map fun a => (a,b,c)

def Triangle (f : Face) := f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 8

theorem triangle_mem {f : Face} (h : Triangle f) : f ∈ faces := by
  obtain ⟨a,b,c⟩ := f
  exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr h.2.2,List.mem_flatMap.mpr
    ⟨b,List.mem_range.mpr h.2.1,List.mem_map.mpr ⟨a,List.mem_range.mpr h.1,rfl⟩⟩⟩

def sign (z : Int) : Int := if z < 0 then -1 else if z > 0 then 1 else 0

def required (f : Face) : Int :=
  if (List.range 8).all (fun v => decide (0 ≤ side f v)) then 1
  else if (List.range 8).all (fun v => decide (side f v ≤ 0)) then -1
  else 0

/-- Match a sorted triple to the opposite vertex of a sorted tetrahedron. -/
def opposite (f : Face) (t : Tet) : Option Nat :=
  let (a,b,c,d) := t
  if f == (a,b,c) then some d
  else if f == (a,b,d) then some c
  else if f == (a,c,d) then some b
  else if f == (b,c,d) then some a
  else none

def owns (t : Tet) (f : Face) : Bool := (opposite f t).isSome

def incidence (f : Face) (t : Tet) : Int :=
  match opposite f t with
  | some d => sign (side f d)
  | none => 0

/-- Every face has the prescribed signed sum. This also permits
oriented chains with multiplicity whenever they satisfy the equations. -/
structure Balanced (T : List Tet) : Prop where
  sorted : ∀ t ∈ T, Sorted t
  boundary : ∀ f ∈ faces, total (incidence f) T = required f

def marks : List Mark :=
  [((0,1,2),(1,2,4)),((0,1,3),(1,3,5)),((0,2,3),(2,3,6)),
   ((1,4,7),(1,5,7)),((2,4,7),(2,6,7)),((3,5,7),(3,6,7))]

def shell : List Face :=
  marks.flatMap fun m => [m.1,m.2]

def touches (t : Tet) (m : Mark) : Bool := owns t m.1 || owns t m.2

def slots (t : Tet) : Int := capacity touches marks t

/-- A dual adjacency needs a shared triangle. Each exterior label is
incident to either face owner. Common ownership gives one neighbor. -/
def adjacency : Node Tet Mark → Node Tet Mark → Prop
  | .core s, .core t => s ≠ t ∧ ∃ f ∈ faces, owns s f = true ∧ owns t f = true
  | .ext m, .core t => touches t m = true
  | .core t, .ext m => touches t m = true
  | .ext _, .ext _ => False

theorem weak (x y : Node Tet Mark) : adjacency x y → allowed touches x y := by
  cases x <;> cases y <;> intro edge <;> first | exact edge | trivial

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem count : cells.length = 70 ∧ faces.length = 56 ∧ marks.length = 6 := by decide

theorem general_position : cells.all (fun t => volume t != 0) = true := by decide

theorem supports :
    faces.all (fun f => (required f != 0) == shell.contains f) = true ∧
      shell.all (fun f => faces.contains f) = true ∧ shell.Nodup ∧
      (List.range 8).all (fun v => shell.any fun f =>
        v == f.1 || v == f.2.1 || v == f.2.2) = true := by decide

theorem marks_nodup : marks.Nodup := by decide

#print axioms sorted_mem
#print axioms general_position
#print axioms supports
#print axioms marks_nodup

theorem nondegenerate {t : Tet} (valid : Sorted t) : volume t ≠ 0 := by
  exact bne_iff_ne.mp (List.all_eq_true.mp general_position t (sorted_mem valid))

theorem marked_iff {f : Face} (valid : Triangle f) : required f ≠ 0 ↔ f ∈ shell := by
  have test : (required f != 0) = shell.contains f :=
    beq_iff_eq.mp (List.all_eq_true.mp supports.1 f (triangle_mem valid))
  rw [← bne_iff_ne,test,List.contains_iff_mem]

theorem incident (v : Nat) (valid : v < 8) :
    ∃ f ∈ shell, v = f.1 ∨ v = f.2.1 ∨ v = f.2.2 := by
  have test := List.all_eq_true.mp supports.2.2.2 v (List.mem_range.mpr valid)
  simp only [List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at test
  obtain ⟨f,mem,e⟩ := test
  exact ⟨f,mem,or_assoc.mp e⟩

#print axioms nondegenerate
#print axioms marked_iff
#print axioms incident
end EightPoints
