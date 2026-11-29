import Std

namespace EndpointEmbeddings

/- Position indices are zero-based. Slots are represented in reverse order so
that a list beginning with the newest slot extends its tail by one position. -/
structure Slot where
  cell : Nat
  adjacent : Bool

/-- The predecessor positions to try for a slot at position i. -/
def predecessors (adjacent : Bool) (i : Nat) : List Nat :=
  if adjacent then
    match i with
    | 0 => []
    | n + 1 => [n]
  else List.range i

/-- Enumerate each assignment of positions to the slots, ending at i.
Both the input slots and the returned assignments have the newest entry first. -/
def embeddings (cellAt : Nat → Nat) : List Slot → Nat → List (List Nat)
  | [], _ => []
  | [slot], i =>
    if i = 0 ∧ cellAt i = slot.cell then [[i]] else []
  | slot :: previous :: earlier, i =>
    if cellAt i = slot.cell then
      (predecessors slot.adjacent i).flatMap
        (fun a => (embeddings cellAt (previous :: earlier) a).map (i :: ·))
    else []

/-- For the adjacent transition at a positive position, only the preceding
position contributes. For the unrestricted transition, all earlier positions
contribute. A mismatch gives zero, as does an adjacent transition at zero. -/
theorem length_step (cellAt : Nat → Nat) (slot previous : Slot)
    (earlier : List Slot) (i : Nat) :
    (embeddings cellAt (slot :: previous :: earlier) i).length =
      if cellAt i = slot.cell then
        if slot.adjacent then
          match i with
          | 0 => 0
          | n + 1 => (embeddings cellAt (previous :: earlier) n).length
        else ((List.range i).map
          (fun a => (embeddings cellAt (previous :: earlier) a).length)).sum
      else 0 := by
  simp only [embeddings, List.length_flatMap, List.length_map]
  split
  · cases h : slot.adjacent <;> cases i <;> simp [predecessors, h]
  · rfl

/-- The base row places the first slot at zero when its cell matches. -/
theorem length_initial (cellAt : Nat → Nat) (slot : Slot) (i : Nat) :
    (embeddings cellAt [slot] i).length =
      if i = 0 ∧ cellAt i = slot.cell then 1 else 0 := by
  simp only [embeddings]
  split <;> rfl

/-- The geometric signatures impose only cell matches and these index constraints. -/
def Follows (adjacent : Bool) (a i : Nat) : Prop :=
  if adjacent then a + 1 = i else a < i

theorem mem_predecessors (adjacent : Bool) (a i : Nat) :
    a ∈ predecessors adjacent i ↔ Follows adjacent a i := by
  cases adjacent <;> cases i <;> simp [predecessors, Follows]

/-- A legal assignment of positions to the slots, starting at zero.
Each step checks the cell at the new position and its relation to the previous one. -/
inductive Fits (cellAt : Nat → Nat) : List Slot → Nat → List Nat → Prop where
  | initial (slot : Slot) (matchCell : cellAt 0 = slot.cell) :
      Fits cellAt [slot] 0 [0]
  | step (slot previous : Slot) (earlier : List Slot) (a i : Nat) (positions : List Nat)
      (matchCell : cellAt i = slot.cell) (follow : Follows slot.adjacent a i)
      (prior : Fits cellAt (previous :: earlier) a positions) :
      Fits cellAt (slot :: previous :: earlier) i (i :: positions)

/-- Membership certifies both soundness and completeness of the enumeration. -/
theorem mem_embeddings (cellAt : Nat → Nat) (slots : List Slot)
    (i : Nat) (positions : List Nat) :
    positions ∈ embeddings cellAt slots i ↔ Fits cellAt slots i positions := by
  induction slots generalizing i positions with
  | nil =>
    constructor
    · simp [embeddings]
    · intro fit
      cases fit
  | cons slot remaining ih =>
    cases remaining with
    | nil =>
      constructor
      · intro member
        simp [embeddings] at member
        obtain ⟨⟨rfl, cell⟩, rfl⟩ := member
        exact .initial slot cell
      · intro fit
        cases fit with
        | initial _ cell => simp [embeddings, cell]
    | cons previous earlier =>
      constructor
      · intro member
        by_cases cell : cellAt i = slot.cell
        · simp only [embeddings, if_pos cell, List.mem_flatMap, List.mem_map] at member
          obtain ⟨a, predecessor, tail, tailMember, rfl⟩ := member
          exact .step slot previous earlier a i tail cell
            ((mem_predecessors ..).mp predecessor) ((ih ..).mp tailMember)
        · simp [embeddings, cell] at member
      · intro fit
        cases fit with
        | step _ _ _ a _ tail cell follow prior =>
          simp only [embeddings, if_pos cell, List.mem_flatMap, List.mem_map]
          exact ⟨a, (mem_predecessors ..).mpr follow, tail, (ih ..).mpr prior, rfl⟩

private theorem head_of_member {cellAt slots i positions}
    (member : positions ∈ embeddings cellAt slots i) :
    positions.head? = some i := by
  have fit := (mem_embeddings cellAt slots i positions).mp member
  cases fit <;> rfl

private theorem predecessors_nodup (adjacent : Bool) (i : Nat) :
    (predecessors adjacent i).Nodup := by
  cases adjacent <;> cases i <;> simp [predecessors, List.nodup_range]

/-- A legal assignment is counted once. Distinct predecessor positions give
disjoint branches because the predecessor is part of the assignment. -/
theorem embeddings_nodup (cellAt : Nat → Nat) (slots : List Slot) (i : Nat) :
    (embeddings cellAt slots i).Nodup := by
  induction slots generalizing i with
  | nil => simp [embeddings]
  | cons slot remaining ih =>
    cases remaining with
    | nil =>
      simp only [embeddings]
      split <;> simp
    | cons previous earlier =>
      simp only [embeddings]
      split
      · apply List.pairwise_flatMap.mpr
        constructor
        · intro a _
          apply List.pairwise_map.mpr
          exact (ih a).imp (fun different same => different (List.cons.inj same).2)
        · apply (predecessors_nodup slot.adjacent i).imp
          intro a b different x xMember y yMember same
          obtain ⟨xs, xsMember, rfl⟩ := List.mem_map.mp xMember
          obtain ⟨ys, ysMember, rfl⟩ := List.mem_map.mp yMember
          have tails := List.cons.inj same |>.2
          have heads := congrArg List.head? tails
          rw [head_of_member xsMember, head_of_member ysMember] at heads
          exact different (Option.some.inj heads)
      · simp

end EndpointEmbeddings
