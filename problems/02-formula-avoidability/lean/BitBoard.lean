import GroundTape

/-!
A bit in a board stands for one position in the finite marked tape.
The entire reference board is constructed from its five blocks. No
sampling or oracle for the language is used in the proof.
-/

namespace FormulaAvoidability.B5.Marked

private def flags (p : Atom β → Bool) : Tape β → Nat
  | [] => 0
  | x :: u => (if p x then 1 else 0) ||| (flags p u <<< 1)

private theorem flags_bit (p : Atom β → Bool) (t : Tape β) (i : Nat) :
    (flags p t).testBit i = ((t[i]?).map p).getD false := by
  induction t generalizing i with
  | nil => simp [flags]
  | cons a s ih =>
    cases i with
    | zero => cases h : p a <;> simp [flags, h, Nat.testBit_or, Nat.testBit_shiftLeft]
    | succ n =>
      have h : (if p a then 1 else 0 : Nat).testBit (n+1) = false := by
        split
        · rw [show (1:Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]
          simp
        · simp
      rw [flags, Nat.testBit_or, h, Nat.testBit_shiftLeft]
      simp [ih]

private theorem flags_append (p : Atom β → Bool) (s t : Tape β) :
    flags p (s ++ t) = flags p s ||| (flags p t <<< s.length) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp only [flags_bit, List.getElem?_append]
  by_cases h : i < s.length
  · simp [h, show ¬ i ≥ s.length by omega]
  · have le := Nat.le_of_not_lt h
    simp [h, le, List.getElem?_eq_none le]

structure Board (β : Type) where
  width : Nat
  literal : β → Nat
  color : Letter → Nat
  mark : Nat
  nonmark : Nat

structure Scans (B : Board β) (p : Nat) (u : Tape β) : Prop where
  size : p + u.length ≤ B.width
  atom : ∀ (i : Nat) (a : Atom β), u[i]? = some a →
    ((∀ x, (B.literal x).testBit (p+i) = true ↔ a.value = x) ∧
     (∀ x, (B.color x).testBit (p+i) = true ↔ a.parent = x) ∧
     B.mark.testBit (p+i) = a.first ∧ B.nonmark.testBit (p+i) = (!a.first))

variable {B : Board β} {p : Nat} {s t : Tape β}

theorem Scans.prefix (h : Scans B p (s ++ t)) : Scans B p s := by
  refine ⟨by have := h.size; rw [List.length_append] at this; omega, ?_⟩
  intro i a ha
  have hi := (List.getElem?_eq_some_iff.mp ha).choose
  exact h.atom i a (by rw [List.getElem?_append_left hi, ha])

theorem Scans.suffix (h : Scans B p (s ++ t)) : Scans B (p+s.length) t := by
  refine ⟨by have := h.size; rw [List.length_append] at this; omega, ?_⟩
  intro i a ha
  have hi := h.atom (s.length+i) a (by
    rw [List.getElem?_append_right (by omega : s.length ≤ s.length+i),
      Nat.add_sub_cancel_left, ha])
  simpa only [Nat.add_assoc] using hi

def Board.full (B : Board β) : Nat := 2^(B.width+1) - 1

theorem Scans.here (h : Scans B p t) : B.full.testBit p = true := by
  rw [Board.full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have := h.size
  omega

def Board.join (A B : Board β) : Board β where
  width := A.width + B.width
  literal x := A.literal x ||| (B.literal x <<< A.width)
  color x := A.color x ||| (B.color x <<< A.width)
  mark := A.mark ||| (B.mark <<< A.width)
  nonmark := A.nonmark ||| (B.nonmark <<< A.width)

theorem Board.eq_by_masks {M N : Board β} (size : M.width = N.width)
    (letters : ∀ x, M.literal x = N.literal x)
    (colors : ∀ x, M.color x = N.color x)
    (first : M.mark = N.mark) (other : M.nonmark = N.nonmark) : M = N := by
  cases M
  cases N
  rw [Board.mk.injEq]
  exact ⟨size,funext letters,funext colors,first,other⟩

variable [DecidableEq β]

def board (u : Tape β) : Board β where
  width := u.length
  literal x := flags (fun a => decide (a.value = x)) u
  color x := flags (fun a => decide (a.parent = x)) u
  mark := flags Atom.first u
  nonmark := flags (fun a => !a.first) u

theorem board_join (s t : Tape β) : board (s ++ t) = (board s).join (board t) := by
  simp only [Board.join, board, List.length_append, flags_append]

theorem scans_of_infix (h : s <:+: t) : ∃ p, Scans (board t) p s := by
  obtain ⟨p,hp,hi⟩ := List.isInfix_iff.mp h
  refine ⟨p,⟨by change _ ≤ t.length; omega, ?_⟩⟩
  intro i a ha
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have he := hi i lt
  rw [Nat.add_comm i p] at he
  simp [board, flags_bit, he]

def smallBoard (m : Letter → List β) : Nat → Letter → Board β
  | 0 => fun x => board (block m x)
  | j+1 => fun x => (source x).foldr (fun y u => (smallBoard m j y).join u) (board [])

private theorem join_map (F : Letter → Tape β) (u : List Letter) :
    u.foldr (fun y b => (board (F y)).join b) (board []) = board (u.flatMap F) := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.foldr_cons, ih, List.flatMap_cons, board_join]

theorem smallBoard_eq (m : Letter → List β) (j : Nat) :
    smallBoard m j = fun x => board (segment m j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [smallBoard, ih]
    exact join_map (segment m j) (source x)

def Contains (m : Letter → List β) (k : Nat) (B : Board β) : Prop :=
  ∀ s, Present m s → s.length ≤ k → ∃ p, Scans B p s

theorem contains_binary : Contains codingOne 100 (smallBoard codingOne 13 0) := by
  rw [smallBoard_eq]
  exact fun s h l => scans_of_infix (binary_cap s h l)

theorem contains_source : Contains source 44 (smallBoard source 14 0) := by
  rw [smallBoard_eq]
  exact fun s h l => scans_of_infix (source_cap s h l)

#print axioms contains_source
#print axioms contains_binary

end FormulaAvoidability.B5.Marked
