import LiftData

namespace LiftFiltration

/-- Binary vectors are recorded by their nonzero indices in descending order. -/
abbrev Vector := List Nat

def toggle (i : Nat) : Vector → Vector
  | [] => [i]
  | j :: rest =>
    if i > j then i :: j :: rest else if i = j then rest else j :: toggle i rest

def add (u v : Vector) : Vector :=
  v.foldl (fun a i => toggle i a) u

/-- Insert a column into an echelon basis ordered by decreasing leading index. -/
def insert (v : Vector) : List Vector → List Vector
  | [] => if v.isEmpty then [] else [v]
  | w :: ws =>
    match v, w with
    | [], _ => w :: ws
    | _, [] => insert v ws
    | i :: _, j :: _ =>
      if i > j then v :: w :: ws else
      if i = j then w :: insert (add v w) ws else w :: insert v ws

def rank (columns : List Vector) :=
  (columns.foldl (fun basis v => insert v basis) []).length

def columns := LiftData.generators.map fun g => g.2.2

def boundary (v : Vector) : Vector :=
  v.foldl (fun sum i => add sum (columns[i]!)) []

def low (cut : Int) : Vector :=
  (List.range columns.length).filter fun i => (LiftData.generators[i]!).1 ≤ cut

/-- Dimensions: F, d(F), B=d(C), and the projection of B to C/F. -/
def dims (cut : Int) : Nat × Nat × Nat × Nat :=
  let f := low cut
  (f.length, rank (f.map fun i => columns[i]!), rank columns,
    rank (columns.map fun v => v.filter fun j => j ∉ f))

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem squareZero : columns.all (fun v => (boundary v).isEmpty) = true := by decide +kernel

theorem filtered : LiftData.generators.all (fun g =>
    g.2.2.all fun j => j < columns.length && (LiftData.generators[j]!).1 ≤ g.1) = true := by
  decide +kernel

theorem total : (columns.length, rank columns) = (63,31) := by decide +kernel
theorem zeroCut : dims 0 = (43,16,31,4) := by decide +kernel
theorem oneCut : dims 1 = (59,27,31,0) := by decide +kernel

/-- dim im(H(F) → H(C)) = dim F − rank d|F − dim(B ∩ F). -/
def imageDimension (cut : Int) :=
  let (n, restricted, allColumns, projected) := dims cut
  n - restricted - (allColumns - projected)

theorem firstNonzeroBetweenCuts :
    imageDimension 0 = 0 ∧ imageDimension 1 = 1 := by
  simp [imageDimension, zeroCut, oneCut]

end LiftFiltration
