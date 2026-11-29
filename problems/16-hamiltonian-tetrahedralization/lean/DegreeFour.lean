import Std

namespace DegreeFour

/-- An entry spells the four distinct vertex labels of a tetrahedron.
    The frozen and additional cells correspond to degree4/verify.py. -/
def frozen : List String := ["abph", "acpq", "adqk"]

def firstCompletion : List String := frozen ++ ["abcp", "abcx", "acdq", "acdx"]
def secondCompletion : List String := frozen ++ ["abcp", "abcx", "acqx", "adqx", "cdqx"]

def faceAdjacent (a b : String) : Bool :=
  (a.toList.filter fun v => b.toList.contains v).length == 3

def step : Option String → String → Bool
  | none, _ => true
  | some a, b => faceAdjacent a b

/-- The predecessor is absent at the beginning of a path. -/
def isWalk : Option String → List String → Prop
  | _, [] => True
  | prev, a :: rest => step prev a = true ∧ isWalk (some a) rest

def HasHamiltonianPath (cells : List String) : Prop :=
  ∃ order, order.Perm cells ∧ isWalk none order

/-- Try all next cells, erasing the chosen cell from the remaining multiset. -/
def search : Nat → Option String → List String → Bool
  | 0, _, cells => cells.isEmpty
  | n+1, prev, cells => cells.any fun a =>
      step prev a && search n (some a) (cells.erase a)

/-- Search is equivalent to the existence of a face-adjacent permutation of
    the requested length, for arbitrary lists of cells. -/
theorem search_spec (n : Nat) (prev : Option String) (cells : List String) :
    search n prev cells = true ↔
      ∃ order : List String, order.length = n ∧ order.Perm cells ∧ isWalk prev order := by
  induction n generalizing prev cells with
  | zero =>
    constructor
    · intro h
      have h' : cells = [] := by simpa [search] using h
      subst cells
      exact ⟨[], rfl, .refl _, trivial⟩
    · rintro ⟨order, h, perm, _⟩
      have : cells.length = 0 := perm.length_eq.symm.trans h
      have h' : cells = [] := List.eq_nil_of_length_eq_zero this
      simp [h', search]
  | succ n ih =>
    simp only [search, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨a, mem, edge, sub⟩
      obtain ⟨tail, len, perm, walks⟩ := (ih _ _).mp sub
      exact ⟨a :: tail, by simp [len], List.cons_perm_iff_perm_erase.mpr ⟨mem, perm⟩,
             edge, walks⟩
    · rintro ⟨order, len, perm, walks⟩
      cases order with
      | nil => simp at len
      | cons a tail =>
        obtain ⟨mem, tailperm⟩ := List.cons_perm_iff_perm_erase.mp perm
        exact ⟨a, mem, walks.1, (ih _ _).mpr
          ⟨tail, by simpa using len, tailperm, walks.2⟩⟩

theorem search_iff_path (cells : List String) :
    search cells.length none cells = true ↔ HasHamiltonianPath cells := by
  rw [search_spec]
  constructor
  · rintro ⟨order, _, perm, walks⟩
    exact ⟨order, perm, walks⟩
  · rintro ⟨order, perm, walks⟩
    exact ⟨order, perm.length_eq, perm, walks⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Distinct cells must differ in at least one label, regardless of spelling. -/
def wellFormed (cells : List String) : Bool :=
  cells.all (fun s => s.toList.length == 4 && decide s.toList.Nodup) &&
    decide (cells.Pairwise (fun a b =>
      (a.toList.filter (fun v => b.toList.contains v)).length < 4))

theorem valid_cell_names :
    wellFormed firstCompletion = true ∧ wellFormed secondCompletion = true := by decide

theorem first_nontraceable : ¬ HasHamiltonianPath firstCompletion := by
  rw [← search_iff_path]
  decide

theorem second_nontraceable : ¬ HasHamiltonianPath secondCompletion := by
  rw [← search_iff_path]
  decide

end DegreeFour

#print axioms DegreeFour.valid_cell_names
#print axioms DegreeFour.search_spec
#print axioms DegreeFour.first_nontraceable
#print axioms DegreeFour.second_nontraceable
