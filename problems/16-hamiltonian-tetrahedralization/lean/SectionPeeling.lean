import Std

namespace SectionPeeling

/-- Finite subsets in underlying list order. -/
def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => ((choose n xs).map (x :: ·)) ++ choose (n+1) xs

theorem choose_complete {α : Type} {s l : List α} (h : s.Sublist l) :
    s ∈ choose s.length l := by
  induction h with
  | slnil => exact List.mem_cons_self
  | @cons s l c h ih =>
    cases s with
    | nil => simp [choose]
    | cons x xs => exact List.mem_append_right _ ih
  | cons₂ c h ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

abbrev Edge := List Nat
abbrev Face := List Nat
def outer := [0,1,2]
def inner := [3,4,5]
def vertices := outer ++ inner
def potentialEdges := (choose 2 vertices).filter (fun e => e.any inner.contains)
def missingOptions := choose 3 potentialEdges
def pair (a b : Nat) : Edge := [min a b,max a b]
def adjacent (missing : List Edge) (a b : Nat) :=
  (a != b) && !(missing.contains (pair a b))
def degree (missing : List Edge) (v : Nat) :=
  (vertices.filter (adjacent missing v)).length

/-- Every outer side must have an incident triangle with an inner third
corner; each inner vertex is assumed to have degree at least four. -/
def admissible (m : List Edge) :=
  inner.all (fun v => 4 ≤ degree m v) &&
  (choose 2 outer).all (fun e => inner.any (fun w => e.all (adjacent m w)))

/-- The missing edges pair off all six vertices, always across the two
classes. The underlying sphere graph is therefore an octahedron. -/
def perfectCrossMatching (m : List Edge) : Prop :=
  (∀ e ∈ m, (e.filter outer.contains).length = 1 ∧ (e.filter inner.contains).length = 1) ∧
  ∀ v ∈ vertices, (m.filter (fun e => e.contains v)).length = 1

def faceOK (m : List Edge) (f : Face) :=
  f != outer && (choose 2 f).all (fun e => !m.contains e)
def diskFaces (m : List Edge) := (choose 3 vertices).filter (faceOK m)

theorem census : missingOptions.length = 220 ∧
    (missingOptions.filter admissible).length = 6 ∧
    ∀ m ∈ missingOptions.filter admissible,
      perfectCrossMatching m ∧ (diskFaces m).length = 7 := by
  unfold perfectCrossMatching
  decide +kernel

/-- With canonical labels and subset order, every seven-face triangular
disk satisfying the elementary edge/face counts is exactly the octahedral
boundary with its outer triangular facet removed. The disk gives 12 edges
(three missing from K6) and seven triangular faces by Euler's formula. -/
theorem classification (missing : List Edge) (faces : List Face)
    (onlyInterior : missing.Sublist potentialEdges) (threeMissing : missing.length = 3)
    (localIncidence : admissible missing = true)
    (triangles : faces.Sublist (choose 3 vertices)) (seven : faces.length = 7)
    (present : ∀ f ∈ faces, faceOK missing f = true) :
    perfectCrossMatching missing ∧ faces = diskFaces missing := by
  have h := choose_complete onlyInterior
  rw [threeMissing] at h
  have hh := census.2.2 missing (List.mem_filter.mpr ⟨h,localIncidence⟩)
  refine ⟨hh.1, ?_⟩
  have sub := triangles.filter (faceOK missing)
  rw [List.filter_eq_self.mpr present] at sub
  exact sub.eq_of_length (seven.trans hh.2.symm)

#print axioms census
#print axioms classification
end SectionPeeling
