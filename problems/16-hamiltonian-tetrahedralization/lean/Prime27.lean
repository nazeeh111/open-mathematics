import Std

namespace Prime27

/-- Cubic plane graph with zero-based labels. Entries of a row give its cyclic order. -/
abbrev Rotation := List (List Nat)

def row (r : Rotation) (v : Nat) : List Nat := (r[v]?).getD []

def shift : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

/-- For each cyclic triple (incoming, centre, outgoing), demand the indicated turn. -/
def facialTurns (r : Rotation) (face : List Nat) : Prop :=
  ∀ t ∈ face.zip ((shift face).zip (shift (shift face))),
    (t.1, t.2.2) ∈ (row r t.2.1).zip (shift (row r t.2.1))

def follows (r : Rotation) (path : List Nat) : Prop :=
  ∀ e ∈ path.zip path.tail, e.2 ∈ row r e.1

/-- The listed face boundary and path partition the graph labels without repetitions. -/
structure FaceDeletionPath (r : Rotation) (face path : List Nat) : Prop where
  face_size : 3 ≤ face.length
  path_nonempty : path ≠ []
  facial : facialTurns r face
  partition : (face ++ path).Perm (List.range r.length)
  steps : follows r path

def check (r : Rotation) (face path : List Nat) : Bool :=
  decide (3 ≤ face.length) && !path.isEmpty &&
  (face.zip ((shift face).zip (shift (shift face)))).all (fun t =>
    ((row r t.2.1).zip (shift (row r t.2.1))).contains (t.1, t.2.2)) &&
  (face ++ path).isPerm (List.range r.length) &&
  (path.zip path.tail).all (fun e => (row r e.1).contains e.2)

theorem sound {r : Rotation} {face path : List Nat} (h : check r face path = true) :
    FaceDeletionPath r face path := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem, List.isPerm_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Each surviving label occurs once in the path, with all consecutive steps adjacent. -/
theorem spans_complement {r : Rotation} {face path : List Nat} (h : FaceDeletionPath r face path) :
    path.Nodup ∧ (∀ v, v ∈ path ↔ v < r.length ∧ v ∉ face) ∧ follows r path := by
  have distinct := h.partition.nodup_iff.mpr (List.nodup_range)
  obtain ⟨_, hp, separate⟩ := List.pairwise_append.mp distinct
  refine ⟨hp, ?_, h.steps⟩
  intro v
  have mem := h.partition.mem_iff (a := v)
  simp only [List.mem_append, List.mem_range] at mem
  constructor
  · intro vp
    exact ⟨mem.mp (Or.inr vp), fun vf => separate _ vf _ vp rfl⟩
  · rintro ⟨bound, absent⟩
    exact (mem.mpr bound).resolve_left absent

#print axioms sound
#print axioms spans_complement

end Prime27
