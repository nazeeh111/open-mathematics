import BitBoard
import MarkedRows

/-!
Bit-parallel accounting of possible occurrences. For a true occurrence,
the start bit survives intersection with the shifted support of the next
piece. A zero support discards only impossible concatenations.
-/

namespace FormulaAvoidability.B5.Marked

structure Piece where
  span : Nat
  mask : Nat
  deriving DecidableEq, Repr

def Piece.cat (u v : Piece) : Piece :=
  ⟨u.span + v.span, u.mask &&& (v.mask >>> u.span)⟩

def Board.blank (B : Board β) : Piece := ⟨0, B.full⟩

def Board.digit (B : Board β) (c : β) : Piece := ⟨1, B.literal c⟩

def Board.text (B : Board β) (u : List β) : Piece :=
  u.foldr (fun c t => (B.digit c).cat t) B.blank

def Board.anchor (B : Board β) (m : Letter → List β) (x : Letter) : Piece :=
  ⟨(m x).length, B.mark &&& B.color x⟩

def Board.bracket (B : Board β) (m : Letter → List β) (x : Option Letter) : Piece :=
  x.elim B.blank (B.anchor m)

def Binds (B : Board β) (u : Piece) (s : Tape β) : Prop :=
  u.span = s.length ∧ ∀ i, Scans B i s → u.mask.testBit i = true

variable {B : Board β} {m : Letter → List β} {s t : Tape β} {u v : Piece}

theorem Binds.cat (hu : Binds B u s) (hv : Binds B v t) :
    Binds B (u.cat v) (s ++ t) := by
  refine ⟨by simp [Piece.cat,hu.1,hv.1], ?_⟩
  intro p scan
  change (u.mask &&& (v.mask >>> u.span)).testBit p = true
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hu.1, Nat.add_comm s.length p,
    hu.2 _ scan.prefix, hv.2 _ scan.suffix]
  rfl

theorem Binds.blank (B : Board β) : Binds B B.blank [] :=
  ⟨rfl, fun _ h => h.here⟩

theorem Binds.digit (B : Board β) (a : Atom β) : Binds B (B.digit a.value) [a] := by
  refine ⟨rfl,?_⟩
  intro p h
  exact ((h.atom 0 a rfl).1 a.value).mpr rfl

theorem Binds.text (B : Board β) (s : Tape β) : Binds B (B.text (erase s)) s := by
  induction s with
  | nil => exact Binds.blank B
  | cons a s ih => exact (Binds.digit B a).cat ih

theorem Binds.anchor (B : Board β) (nz : ∀ x, m x ≠ []) (x : Letter) :
    Binds B (B.anchor m x) (block m x) := by
  refine ⟨?_,?_⟩
  · change (m x).length = (block m x).length
    rw [← length_erase, block, erase_annotate]
  intro p h
  obtain ⟨a,t,eq⟩ := List.exists_cons_of_ne_nil (nz x)
  unfold block at h
  rw [eq,annotate] at h
  have ht := h.atom 0 ⟨a,x,true,t.isEmpty⟩ rfl
  change (B.mark &&& B.color x).testBit p = true
  rw [Nat.testBit_and]
  exact Bool.and_eq_true_iff.mpr ⟨ht.2.2.1,(ht.2.1 x).mpr rfl⟩

def capBlock (m : Letter → List β) (x : Option Letter) : Tape β := x.elim [] (block m)

theorem Binds.bracket (B : Board β) (nz : ∀ x, m x ≠ []) (x : Option Letter) :
    Binds B (B.bracket m x) (capBlock m x) := by
  cases x with
  | none => exact Binds.blank B
  | some i => exact Binds.anchor B nz i

/-- A placement also survives in every subexpression, even before
complete assignments to all the variables are known. -/
theorem Piece.test_cat (p : Nat) (u v : Piece) :
    (u.cat v).mask.testBit p = true ↔
    u.mask.testBit p = true ∧ v.mask.testBit (p+u.span) = true := by
  simp only [Piece.cat, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, Nat.add_comm p]

def trace (prev : Bool) (s : Tape β) := if prev then read s else parent s

/-- The trace only observes first marks and the parent colors there. When
a fragment begins in a partial block its initial parent is retained. -/
def Board.observes (B : Board β) : Bool → Tape β → Nat
  | _, [] => B.full
  | prev, a :: s =>
    let rest := B.observes true s >>> 1
    let stamp := if a.first then B.mark else B.nonmark
    if a.first || !prev then stamp &&& B.color a.parent &&& rest else stamp &&& rest

private theorem trace_step (prev : Bool) (a : Atom β) (s : Tape β) :
    trace prev (a :: s) =
      if a.first || !prev then a.parent :: trace true s else trace true s := by
  cases prev <;> cases h : a.first <;> simp [trace, parent, read, h]

theorem trace_eq_of_observes (prev : Bool) (w : Tape β) {p : Nat}
    (len : s.length = w.length) (h : Scans B p s)
    (mask : (B.observes prev w).testBit p = true) :
    trace prev s = trace prev w := by
  induction w generalizing s prev p with
  | nil =>
    have eq : s = [] := by simpa using len
    rw [eq]
  | cons a w ih =>
    cases s with
    | nil => simp at len
    | cons b s =>
    have atom := h.atom 0 b rfl
    have tail : Scans B (p+1) s := Scans.suffix (s := [b]) h
    have short : s.length = w.length := Nat.succ.inj len
    rw [trace_step, trace_step prev a w]
    rw [Board.observes] at mask
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
      Nat.add_comm 1 p, Nat.add_zero] at mask atom
    cases first : a.first <;> cases prev <;>
      simp [first, atom.2.2.1,atom.2.2.2, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.add_comm 1 p] at mask
    · obtain ⟨⟨stamp,c⟩,tailMask⟩ := mask
      rw [stamp,(atom.2.1 _).mp c, ih true short tail tailMask]
    · obtain ⟨stamp,tailMask⟩ := mask
      rw [stamp, ih true short tail tailMask]
      rfl
    · obtain ⟨⟨stamp,c⟩,tailMask⟩ := mask
      rw [stamp,(atom.2.1 _).mp c, ih true short tail tailMask]
    · obtain ⟨⟨stamp,c⟩,tailMask⟩ := mask
      rw [stamp,(atom.2.1 _).mp c, ih true short tail tailMask]

#print axioms Binds.cat
#print axioms Binds.anchor
#print axioms trace_eq_of_observes

end FormulaAvoidability.B5.Marked
