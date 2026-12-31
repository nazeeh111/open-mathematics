import EndCell
import BalanceTape

/-! An executable parse table. The first index is the length, so that
all reads made while filling a row are in rows already appended.
The second index is the left endpoint. Each address stores the three
Boolean answers in both orientations. -/
namespace Morgan.Chart
open DiskWords

structure Answer where
  bounded : Bool
  upper : Bool
  floor : Bool
  deriving Inhabited

structure Both where
  forward : Answer
  reversed : Answer
  deriving Inhabited

abbrev Rows := Array (Array Both)

def fetch (b : Rows) (s : Slice) : Answer :=
  let a := b[s.len]![s.lo]!
  if s.back then a.reversed else a.forward

def bounded (b : Rows) (s : Slice) : Bool := (fetch b s).bounded

def exterior (b : Rows) (p : Bool) (s : Slice) : Bool :=
  if p then (fetch b s).floor else (fetch b s).upper

def answer (t : Tape) (Z : Test) (b : Rows) (s : Slice) : Answer :=
  ⟨cap t Z (bounded b) s,
   parts t Z (bounded b) (exterior b false) false s,
   parts t Z (bounded b) (exterior b true) true s⟩

def fillRow (t : Tape) (Z : Test) (L n : Nat) (b : Rows) : Array Both :=
  Array.ofFn fun i : Fin (L+1) =>
    if i.val+n≤L then
      ⟨answer t Z b ⟨i.val,n,false⟩,answer t Z b ⟨i.val,n,true⟩⟩
    else default

def tabulate (t : Tape) (Z : Test) (L : Nat) : Nat → Rows
  | 0 => #[]
  | n+1 =>
    let b := tabulate t Z L n
    b.push (fillRow t Z L n b)

theorem rows_size (t : Tape) (Z : Test) (L n : Nat) :
    (tabulate t Z L n).size=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tabulate,ih]

theorem row_size (t : Tape) (Z : Test) (L n : Nat) (b : Rows) :
    (fillRow t Z L n b).size=L+1 := by simp [fillRow]

variable {L n : Nat} {t : Tape} {s : Slice} {Z : Test} {b : Rows}

theorem fetch_push (a : s.len<b.size) (r : Array Both) :
    fetch (b.push r) s=fetch b s := by
  unfold fetch
  have f : (b.push r)[s.len]! = b[s.len]! := by
    rw [getElem!_pos _ _ (by simp;omega),Array.getElem_push_lt a,getElem!_pos b _ a]
  rw [f]

theorem fetch_row (a : s.len=b.size) (h : s.Fits L) :
    fetch (b.push (fillRow t Z L s.len b)) s=answer t Z b s := by
  have f : (b.push (fillRow t Z L s.len b))[s.len]! = fillRow t Z L s.len b := by
    rw [getElem!_pos _ _ (by simp;omega),Array.getElem_push,dif_neg (by omega)]
  unfold fetch
  rw [f]
  unfold Slice.Fits at h
  rw [getElem!_pos _ _ (by rw [row_size];omega)]
  simp only [fillRow,Array.getElem_ofFn,if_pos h]
  cases s with
  | mk i j back => cases back <;> rfl

structure Correct (t : Tape) (L n : Nat) (b : Rows) : Prop where
  caps : Available t L n (bounded b)
  ends : ∀ p, Ready t L n (exterior b p) p

theorem fill_correct (z : Balanced t L Z) (c : Correct t L n b) (a : b.size=n) :
    Correct t L (n+1) (b.push (fillRow t Z L n b)) := by
  constructor
  · intro s h l
    by_cases k : s.len<n
    · rw [bounded,fetch_push (by omega)]
      exact c.caps _ h k
    have e : n=s.len := by omega
    rw [e] at a c ⊢
    rw [bounded,fetch_row a.symm h]
    exact cap_iff z c.caps h
  intro p s h l
  by_cases k : s.len<n
  · unfold exterior
    rw [fetch_push (by omega)]
    exact c.ends p _ h k
  have e : n=s.len := by omega
  rw [e] at a c ⊢
  unfold exterior
  rw [fetch_row a.symm h]
  cases p <;> exact parts_iff z c.caps (c.ends _) h

theorem table_correct (z : Balanced t L Z) (n : Nat) :
    Correct t L n (tabulate t Z L n) := by
  induction n with
  | zero =>
    constructor
    · intro s _ l;omega
    intro _ s _ l;omega
  | succ n ih => exact fill_correct z ih (rows_size _ _ _ _)

def table (t : Tape) (L n : Nat) := tabulate t (balanced (totals t L)) L n

theorem ready (t : Tape) (L n : Nat) : Correct t L n (table t L n) :=
  table_correct (lookup_zero _ _) n

#print axioms ready
end Morgan.Chart
