import Piece

/-!
Finite sets of answers for the literal part of a projected gap.
A proposed answer is accepted at a position only after all marks used
by the projection have been matched there. The kernel checks coverage
of every candidate start position by a bitwise intersection.
-/

namespace FormulaAvoidability.B5.Marked

abbrev Words := List (List Letter)

def Board.response (B : Board β) (m : Letter → List β) (prev : Bool)
    (len : Nat) (z : List Letter) : Nat :=
  let full := encode m z
  let expected := if prev then full.take len else full.drop (full.length - len)
  if expected.length == len && trace prev expected == z then B.observes prev expected else 0

def Board.responses (B : Board β) (m : Letter → List β) (prev : Bool)
    (len : Nat) : Words → Nat
  | [] => 0
  | z :: zs => B.response m prev len z ||| B.responses m prev len zs

def boundarySize (m : Letter → List β) (x : Option Letter) : Nat :=
  x.elim 0 (fun i => (m i).length)

def coversAnswers (B : Board β) (m : Letter → List β)
    (prev next : Option Letter) (u : Piece) (answers : Words) : Bool :=
  let before := boundarySize m prev
  let inside := u.span - before - boundarySize m next
  let allowed := B.responses m prev.isSome inside answers
  u.mask &&& (allowed >>> before) == u.mask

variable {B : Board β} {m : Letter → List β} {t : Tape β} {p : Nat}
  {prev next : Option Letter} {u : Piece} {z : List Letter} {answers : Words}

theorem boundary_len (m : Letter → List β) (prev : Option Letter) :
    (capBlock m prev).length = boundarySize m prev := by
  cases prev with
  | none => rfl
  | some i =>
    change (block m i).length = (m i).length
    rw [← length_erase, block, erase_annotate]

private theorem correct_response (prev : Bool) (s : Scans B p t)
    (h : (B.response m prev t.length z).testBit p = true) : trace prev t = z := by
  let full := encode m z
  let w := if prev then full.take t.length else full.drop (full.length - t.length)
  change (if w.length == t.length && trace prev w == z then B.observes prev w else
    0).testBit p = true at h
  by_cases good : (w.length == t.length && trace prev w == z) = true
  · rw [if_pos good] at h
    obtain ⟨len,word⟩ := Bool.and_eq_true_iff.mp good
    exact (trace_eq_of_observes prev w (eq_of_beq len).symm s h).trans (eq_of_beq word)
  · rw [if_neg good] at h
    simp at h


theorem correct_responses (prev : Bool) (s : Scans B p t)
    (h : (B.responses m prev t.length answers).testBit p = true) :
    trace prev t ∈ answers := by
  induction answers with
  | nil => simp [Board.responses] at h
  | cons z zs ih =>
    rw [Board.responses, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (.inl (correct_response prev s h))
    · exact List.mem_cons_of_mem _ (ih h)

/-- The true marked occurrence of one seam. Both adjacent whole blocks
are included if there is another projected variable on that side. -/
def Genuine (B : Board β) (m : Letter → List β) (prev next : Option Letter)
    (u : Piece) (z : List Letter) : Prop :=
  ∃ t, Present m (capBlock m prev ++ t ++ capBlock m next) ∧
    Binds B u (capBlock m prev ++ t ++ capBlock m next) ∧
    trace prev.isSome t = z

theorem Genuine.possible {k : Nat} (h : Genuine B m prev next u z)
    (cap : Contains m k B) (small : u.span ≤ k) : u.mask ≠ 0 := by
  obtain ⟨t,present,b,_⟩ := h
  obtain ⟨i,scan⟩ := cap _ present (by rwa [← b.1])
  intro zero
  have bit := b.2 i scan
  simp [zero] at bit

theorem Genuine.replied {k : Nat} (h : Genuine B m prev next u z)
    (cap : Contains m k B) (small : u.span ≤ k)
    (ok : coversAnswers B m prev next u answers = true) : z ∈ answers := by
  obtain ⟨t,present,b,rfl⟩ := h
  obtain ⟨i,scan⟩ := cap _ present (by rwa [← b.1])
  have start := b.2 i scan
  have inner : Scans B (boundarySize m prev+i) t := by
    rw [Nat.add_comm, ← boundary_len]
    exact scan.prefix.suffix
  have len : u.span - boundarySize m prev - boundarySize m next = t.length := by
    rw [b.1,List.length_append,List.length_append,boundary_len,boundary_len]
    omega
  apply correct_responses _ inner (m := m)
  have bits := congrArg (fun k : Nat => k.testBit i) (eq_of_beq ok)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, start, Bool.true_and, len] at bits
  exact bits

#print axioms Genuine.possible
#print axioms Genuine.replied

end FormulaAvoidability.B5.Marked
