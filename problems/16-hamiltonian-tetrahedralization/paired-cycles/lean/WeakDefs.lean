import PairedCycleDefs

/-!
Ternary signs for the five-site and seven-site cycle certificates.
Zero is an exact vanishing determinant. It may occur in a packet, but
never on a rim tetrahedron actually used in a certificate.
-/

namespace PairedCycles.Weak

inductive Sign where
  | neg | zero | pos
deriving DecidableEq, BEq

open Sign

abbrev Word := Nat → Nat → Nat → Nat → Sign

def signed (s : Bool) : Sign := if s then pos else neg

/-- All 21 allowed packets. Besides the flat row there are two constants,
eight proper changes and ten changes via one zero. -/
inductive Row : Sign → Sign → Sign → Sign → Sign → Prop where
  | flat : Row zero zero zero zero zero
  | constant (s : Bool) : Row (signed s) (signed s) (signed s) (signed s) (signed s)
  | cut1 (s : Bool) : Row (signed s) (signed !s) (signed !s) (signed !s) (signed !s)
  | cut2 (s : Bool) : Row (signed s) (signed s) (signed !s) (signed !s) (signed !s)
  | cut3 (s : Bool) : Row (signed s) (signed s) (signed s) (signed !s) (signed !s)
  | cut4 (s : Bool) : Row (signed s) (signed s) (signed s) (signed s) (signed !s)
  | gap0 (s : Bool) : Row zero (signed !s) (signed !s) (signed !s) (signed !s)
  | gap1 (s : Bool) : Row (signed s) zero (signed !s) (signed !s) (signed !s)
  | gap2 (s : Bool) : Row (signed s) (signed s) zero (signed !s) (signed !s)
  | gap3 (s : Bool) : Row (signed s) (signed s) (signed s) zero (signed !s)
  | gap4 (s : Bool) : Row (signed s) (signed s) (signed s) (signed s) zero

/-- Lexicographic order of the four-subsets of each increasing five-set. -/
def Packet (m : Nat) (w : Word) : Prop :=
  ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < m →
    Row (w a b c d) (w a b c e) (w a b d e) (w a c d e) (w b c d e)

def Flat (m : Nat) (w : Word) : Prop :=
  ∀ a b c d : Nat, a < b → b < c → c < d → d < m → w a b c d = zero

/-- Exactly the same check on cells, oriented faces and exterior nodes as
in the binary proof. Every rim determinant is required to be nonzero
and to have the indicated orientation. -/
def Agrees (w : Word) : List Cell → Prop
  | [] => True
  | t :: rest =>
      if 2 ≤ t.a then
        w (t.a-2) (t.b-2) (t.c-2) (t.d-2) = signed t.pos ∧ Agrees w rest
      else Agrees w rest

def Solution (m : Nat) (w : Word) : Prop :=
  ∃ tour : List Cell, check m tour = true ∧ Agrees w tour

/-- In a three-term subsequence of a legal row, equal ends force an
equal middle. A zero at either end forces equality of the other two. -/
def triple (x y z : Sign) : Bool :=
  (x != z || y == x) && (x != zero || y == z) && (z != zero || x == y)

structure Projections (a b c d e : Sign) : Prop where
  p012 : triple a b c = true
  p013 : triple a b d = true
  p014 : triple a b e = true
  p023 : triple a c d = true
  p024 : triple a c e = true
  p034 : triple a d e = true
  p123 : triple b c d = true
  p124 : triple b c e = true
  p134 : triple b d e = true
  p234 : triple c d e = true

theorem Row.projections {a b c d e : Sign} (h : Row a b c d e) :
    Projections a b c d e := by
  cases h
  case flat => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    rename_i s
    cases s <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- These three implications are closed computations at every use in
the generated decision tree. -/
abbrev Only (s : Sign) (test : Sign → Bool) : Prop :=
  (test neg = true → neg = s) ∧ (test zero = true → zero = s) ∧
  (test pos = true → pos = s)

private theorem determine {s t : Sign} {test : Sign → Bool}
    (one : Only s test) (ok : test t = true) : t = s := by
  cases t with
  | neg => exact one.1 ok
  | zero => exact one.2.1 ok
  | pos => exact one.2.2 ok

theorem left {a b c x y z : Sign} (h : triple a b c = true)
    (f : b = y) (g : c = z) (u : Only x (fun t => triple t y z)) : a = x := by
  subst y z
  exact determine u h

theorem middle {a b c x y z : Sign} (h : triple a b c = true)
    (f : a = x) (g : c = z) (u : Only y (fun t => triple x t z)) : b = y := by
  subst x z
  exact determine u h

theorem right {a b c x y z : Sign} (h : triple a b c = true)
    (f : a = x) (g : b = y) (u : Only z (triple x y)) : c = z := by
  subst x y
  exact determine u h

theorem splitSign {P : Prop} (x : Sign)
    (n : x = neg → P) (z : x = zero → P) (p : x = pos → P) : P := by
  cases x
  · exact n rfl
  · exact z rfl
  · exact p rfl

/-- A bounded conjunction records all four-subsets in the flat case. -/
def Below (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => P n ∧ Below P n

private theorem takeBelow {P : Nat → Prop} {m : Nat} (h : Below P m)
    {i : Nat} (lt : i < m) : P i := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ m ih =>
    have t : P m ∧ Below P m := h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
    | inl l => exact ih t.2 l
    | inr e => subst i; exact t.1

def AllZero (m : Nat) (w : Word) : Prop :=
  Below (fun d => Below (fun c => Below (fun b =>
    Below (fun a => w a b c d = zero) b) c) d) m

theorem allZero {m : Nat} {w : Word} (h : AllZero m w) : Flat m w :=
  fun _ _ _ _ ab bc cd dm =>
    takeBelow (takeBelow (takeBelow (takeBelow h dm) cd) bc) ab

end PairedCycles.Weak
