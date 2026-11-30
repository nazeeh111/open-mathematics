import Std

/-!
Boolean decoding for normalized clause and fanout ports. The successor
iterates are the occurrence cycles of a vertex. The construction of
a physical frame or a geometric matching is separate from this file.
-/

namespace MapFolding.MidpointMatching

abbrev Occurrence (Edge : Type) := Edge × Fin 3

def follow (next : Occurrence Edge → Occurrence Edge) :
    Nat → Occurrence Edge → Occurrence Edge
  | 0, o => o
  | k+1, o => next (follow next k o)

structure Wiring (Vertex Edge : Type) where
  vertex : Occurrence Edge → Vertex
  successor : Occurrence Edge → Occurrence Edge
  leftForbidden : Edge → Bool
  stays : ∀ o, vertex (successor o) = vertex o
  connected : ∀ o p, vertex o = vertex p →
    ∃ k, follow successor k o = p

/-- Clause ports are read in the same normalized polarity. A fanout with
middle value b has outer port values !b, !b. -/
structure Ports (Edge : Type) where
  leftClause : Occurrence Edge → Bool
  rightClause : Occurrence Edge → Bool
  leftMiddle : Occurrence Edge → Bool
  rightMiddle : Occurrence Edge → Bool

def Compatible (w : Wiring Vertex Edge) (p : Ports Edge) : Prop :=
  (∀ o, p.leftClause o = p.rightMiddle o) ∧
  (∀ o, p.rightClause o = p.leftMiddle o) ∧
  (∀ o, (!p.leftMiddle o) = (!p.rightMiddle o)) ∧
  (∀ o, (!p.leftMiddle (w.successor o)) = (!p.rightMiddle o)) ∧
  (∀ e, ¬ ∀ j, p.leftClause (e,j) = w.leftForbidden e) ∧
  (∀ e, ¬ ∀ j, p.rightClause (e,j) = !w.leftForbidden e)

def Nonmonochromatic (w : Wiring Vertex Edge) (color : Vertex → Bool) : Prop :=
  ∀ e, (∃ i : Fin 3, color (w.vertex (e,i)) = true) ∧
       (∃ j : Fin 3, color (w.vertex (e,j)) = false)

private theorem same_of_not_same {a b : Bool} (h : (!a) = (!b)) : a = b := by
  simpa using congrArg Bool.not h

private theorem constant_along_orbit (val : Occurrence Edge → Bool)
    (next : Occurrence Edge → Occurrence Edge) (equal : ∀ o, val (next o) = val o)
    (n : Nat) (o : Occurrence Edge) :
    val (follow next n o) = val o := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (equal (follow next n o)).trans ih

/-- The matched positive ports force a single color on each vertex's
occurrences. The two clause copies exclude the two monochromatic cases. -/
theorem decode (w : Wiring Vertex Edge) (p : Ports Edge) (matched : Compatible w p) :
    ∃ color : Vertex → Bool, Nonmonochromatic w color ∧
      ∀ o, color (w.vertex o) = p.leftMiddle o := by
  classical
  obtain ⟨left, right, identity, successor, leftClause, rightClause⟩ := matched
  have middle : ∀ o, p.leftMiddle o = p.rightMiddle o :=
    fun o => same_of_not_same (identity o)
  have sameVertex : ∀ o r, w.vertex o = w.vertex r → p.leftMiddle o = p.leftMiddle r := by
    intro o r shared
    obtain ⟨k, reached⟩ := w.connected o r shared
    have step (a : Occurrence Edge) : p.leftMiddle (w.successor a) = p.leftMiddle a :=
      (same_of_not_same (successor a)).trans (middle a).symm
    have eq := constant_along_orbit p.leftMiddle w.successor step k o
    rw [reached] at eq
    exact eq.symm
  let color (v : Vertex) : Bool :=
    if h : ∃ o, w.vertex o = v then p.leftMiddle (Classical.choose h) else false
  have recovers (o : Occurrence Edge) : color (w.vertex o) = p.leftMiddle o := by
    have hasOccurrence : ∃ y, w.vertex y = w.vertex o := ⟨o,rfl⟩
    unfold color
    rw [dif_pos hasOccurrence]
    exact sameVertex _ _ (Classical.choose_spec hasOccurrence)
  refine ⟨color, ?_, recovers⟩
  intro e
  have nonconstant (bit : Bool) : ¬ ∀ j : Fin 3, color (w.vertex (e,j)) = bit := by
    intro mono
    by_cases polarity : bit = w.leftForbidden e
    · apply leftClause e
      intro j
      exact (left (e,j)).trans ((middle (e,j)).symm.trans
        ((recovers (e,j)).symm.trans ((mono j).trans polarity)))
    · have opposite : bit = !w.leftForbidden e := by
        cases bit <;> cases h : w.leftForbidden e <;> simp [h] at polarity ⊢
      apply rightClause e
      intro j
      exact (right (e,j)).trans ((recovers (e,j)).symm.trans ((mono j).trans opposite))
  constructor
  · by_cases h : ∃ j : Fin 3, color (w.vertex (e,j)) = true
    · exact h
    · exfalso
      apply nonconstant false
      intro j
      cases bit : color (w.vertex (e,j)) with
      | false => rfl
      | true => exact False.elim (h ⟨j,bit⟩)
  · by_cases h : ∃ j : Fin 3, color (w.vertex (e,j)) = false
    · exact h
    · exfalso
      apply nonconstant true
      intro j
      cases bit : color (w.vertex (e,j)) with
      | false => exact False.elim (h ⟨j,bit⟩)
      | true => rfl

/-- Assign every normalized input and fanout middle port the color of its
vertex. The successor matching and both clauses are then satisfied. -/
theorem encode (w : Wiring Vertex Edge) (color : Vertex → Bool)
    (proper : Nonmonochromatic w color) :
    ∃ p : Ports Edge, Compatible w p ∧ ∀ o, p.leftMiddle o = color (w.vertex o) := by
  let value (o : Occurrence Edge) := color (w.vertex o)
  have nonconstant (e : Edge) (bit : Bool) :
      ¬ ∀ j : Fin 3, value (e,j) = bit := by
    intro mono
    cases bit with
    | false =>
      obtain ⟨j, truePort⟩ := (proper e).1
      have falsePort := mono j
      simp only [value, truePort] at falsePort
      contradiction
    | true =>
      obtain ⟨j, falsePort⟩ := (proper e).2
      have truePort := mono j
      simp only [value, falsePort] at truePort
      contradiction
  refine ⟨⟨value,value,value,value⟩, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_,
    fun e => nonconstant e (w.leftForbidden e),
    fun e => nonconstant e (!w.leftForbidden e)⟩, fun _ => rfl⟩
  intro o
  simp [value, w.stays o]

theorem matching_iff_coloring (w : Wiring Vertex Edge) :
    (∃ p : Ports Edge, Compatible w p) ↔
    ∃ color : Vertex → Bool, Nonmonochromatic w color := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨color, proper, _⟩ := decode w p h
    exact ⟨color, proper⟩
  · rintro ⟨color, h⟩
    obtain ⟨p, matched, _⟩ := encode w color h
    exact ⟨p, matched⟩

end MapFolding.MidpointMatching
