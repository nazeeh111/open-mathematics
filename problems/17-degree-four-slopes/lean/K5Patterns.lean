import Std

set_option autoImplicit false

namespace DegreeFourSlopes.K5Patterns

private def decideExistsFin :
    (n : Nat) → (P : Fin n → Prop) → DecidablePred P → Decidable (∃ i, P i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, P, inst =>
    letI : Decidable (P 0) := inst 0
    letI : Decidable (∃ i : Fin n, P i.succ) :=
      decideExistsFin n (fun i => P i.succ) (fun i => inst i.succ)
    decidable_of_iff _ Fin.exists_fin_succ.symm

local instance (n : Nat) (P : Fin n → Prop) [inst : DecidablePred P] :
    Decidable (∃ i, P i) := decideExistsFin n P inst

abbrev Vertex := Fin 5
abbrev Edge := Vertex × Vertex
abbrev Comparison := Edge × Edge

def edge (u v : Vertex) : Edge :=
  if u ≤ v then (u, v) else (v, u)

def compareEdges (e f : Edge) : Comparison :=
  if e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 ≤ f.2) then (e, f) else (f, e)

def compare (u v w x : Vertex) : Comparison :=
  compareEdges (edge u v) (edge w x)

/-- Enumerate the four vertices other than the specified vertex, in order. -/
def skip (omitted : Vertex) (i : Fin 4) : Vertex :=
  ⟨if i.val < omitted.val then i.val else i.val + 1, by
    have hi := i.isLt
    split <;> omega⟩

/-- The three ways to pair up the four vertices that remain. -/
def matching (omitted : Vertex) (choice : Fin 3) : Comparison :=
  let a := skip omitted 0
  let b := skip omitted 1
  let c := skip omitted 2
  let d := skip omitted 3
  if choice = 0 then compare a b c d
  else if choice = 1 then compare a c b d
  else compare a d b c

def avoids (omitted u v w x : Vertex) : Bool :=
  [omitted, u, v, w, x].eraseDups.length == 5

/-- Every comparison of disjoint edges omitting the specified vertex appears. -/
theorem matching_complete :
    ∀ omitted u v w x : Vertex, avoids omitted u v w x = true →
      ∃ choice : Fin 3, compare u v w x = matching omitted choice := by decide +kernel

def pattern (center : Vertex) (a b c d : Fin 3) : List Comparison :=
  [matching (skip center 0) a, matching (skip center 1) b,
   matching (skip center 2) c, matching (skip center 3) d]

def usesEightEdges (comparisons : List Comparison) : Bool :=
  (comparisons.flatMap fun (e, f) => [e, f]).eraseDups.length == 8

/-- Representatives for the six cyclic orders of four labels, with label 0 first. -/
def order (i : Fin 6) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  if i = 0 then (0, 1, 2, 3)
  else if i = 1 then (0, 1, 3, 2)
  else if i = 2 then (0, 2, 1, 3)
  else if i = 3 then (0, 2, 3, 1)
  else if i = 4 then (0, 3, 1, 2)
  else (0, 3, 2, 1)

/-- In cyclic order a,b,c,d, compare center–a with c–d, center–b with
d–a, center–c with a–b, and center–d with b–c. -/
def cyclePattern (center : Vertex) (i : Fin 6) : List Comparison :=
  let (a, b, c, d) := order i
  let a := skip center a
  let b := skip center b
  let c := skip center c
  let d := skip center d
  [compare center a c d, compare center b d a,
   compare center c a b, compare center d b c]

/-- Four comparisons with distinct omissions and eight distinct edges have the
cyclic form. The center is the one vertex that no comparison omits.
The comparison list may be reordered. -/
theorem matching_pattern_classification :
    ∀ (center : Vertex) (a b c d : Fin 3),
      usesEightEdges (pattern center a b c d) = true ↔
        ∃ i : Fin 6, (pattern center a b c d).Perm (cyclePattern center i) := by
  decide +kernel

/-- The classification applies directly to comparisons specified by edge
endpoints and listed in order of their omitted vertices. -/
theorem classify_comparisons (center : Vertex) (comparisons : Fin 4 → Comparison)
    (h : ∀ i, ∃ u v w x : Vertex,
      avoids (skip center i) u v w x = true ∧ comparisons i = compare u v w x)
    (hEight : usesEightEdges [comparisons 0, comparisons 1, comparisons 2, comparisons 3] = true) :
    ∃ i : Fin 6, [comparisons 0, comparisons 1, comparisons 2, comparisons 3].Perm
      (cyclePattern center i) := by
  have choices (i : Fin 4) : ∃ j : Fin 3, comparisons i = matching (skip center i) j := by
    obtain ⟨u, v, w, x, hv, hc⟩ := h i
    rw [hc]
    exact matching_complete _ _ _ _ _ hv
  obtain ⟨a, ha⟩ := choices 0
  obtain ⟨b, hb⟩ := choices 1
  obtain ⟨c, hc⟩ := choices 2
  obtain ⟨d, hd⟩ := choices 3
  rw [ha, hb, hc, hd] at hEight ⊢
  exact (matching_pattern_classification center a b c d).mp hEight

def allPatterns (center : Vertex) : List (List Comparison) :=
  let choices : List (Fin 3) := [0, 1, 2]
  choices.flatMap fun a => choices.flatMap fun b =>
    choices.flatMap fun c => choices.map fun d => pattern center a b c d

/-- For each fixed center there are six admissible choices of the four
comparison matchings. -/
theorem pattern_count :
    ∀ center : Vertex,
      ((allPatterns center).filter usesEightEdges).eraseDups.length = 6 := by decide +kernel

end DegreeFourSlopes.K5Patterns

#print axioms DegreeFourSlopes.K5Patterns.matching_complete
#print axioms DegreeFourSlopes.K5Patterns.matching_pattern_classification
#print axioms DegreeFourSlopes.K5Patterns.classify_comparisons
#print axioms DegreeFourSlopes.K5Patterns.pattern_count
