import RAMSlice

/-!
# The six flags for one interval

Each scan asks a straight-line question at every potential split.
The code for either orientation is generated once, independently of n.
-/
namespace Morgan.Chart.RAM.Rules
open Expr

local infixl:35 " ⋏ " => Expr.andB
local infixl:30 " ⋎ " => Expr.orB

def here {c : Bool} (reverse : Bool) : Addr c := ⟨.reg .i,.reg .j,reverse⟩
def current (s : Frame) (reverse : Bool) : Slice := ⟨s.i,s.j,reverse⟩
def index : N false := .reg .k

/-- Try the three binary rules. The remaining rules use no split. -/
def join (a : Addr false) (k : N false) : B false :=
  let l := a.take k
  let r := a.drop (k+1)
  let x := (a.tail.take k).flip
  let y := (a.initial.drop k).flip
  (eqN (a.letter k) 3 ⋏ l.cap ⋏ r.cap ⋏ r.zero) ⋎
  (eqN (a.letter (a.len-1)) 3 ⋏ (a.initial.take k).cap ⋏ y.cap ⋏ y.zero) ⋎
  (eqN (a.letter 0) 3 ⋏ x.cap ⋏ (a.tail.drop k).cap ⋏ a.zero)

theorem join_eq (s : Frame) (a : Addr false) (k : N false) :
    (join a k).run s =
      branch (letters s.w) (Flat.equalEnds s.pref) (Flat.inside (span s.w) s.cells)
        (a.atF s) (k.run s) := by
  simp only [join,run_andB,run_orB,run_eqN,Addr.letter_eq,Addr.zero_eq,Addr.cap_eq,
    Addr.take_eq,Addr.drop_eq,Addr.initial_eq,Addr.tail_eq,Addr.flip_eq,run_add,
    run_sub,run0,run1,run3]
  rfl

def bounded (reverse : Bool) : B true :=
  let a : Addr true := here reverse
  let b := a.letter (a.len-1)
  .mux (eqN a.len 0) no
    ((eqN a.len 1 ⋏ eqN b 2) ⋎
     (ltN b 2 ⋏ a.initial.cap) ⋎
     (ltN 1 a.len ⋏ ltN b 2 ⋏ eqN (a.letter 0) b ⋏
         a.initial.tail.cap ⋏ a.initial.tail.zero) ⋎
     .any (.reg .j) (join (here reverse) index))

theorem join_scan (s : Frame) (r : Bool) (h : s.j ≤ span s.w+1) :
    (Expr.any (.reg .j) (join (here r) index)).run s =
    scan s.j (branch (letters s.w) (Flat.equalEnds s.pref)
      (Flat.inside (span s.w) s.cells) (current s r)) := by
  rw [run_any (.reg .j) _ s h]
  simp only [join_eq]
  rfl

theorem cap_eq (s : Frame) (r : Bool) (h : s.j ≤ span s.w+1) :
    (bounded r).run s =
    cap (letters s.w) (Flat.equalEnds s.pref) (Flat.inside (span s.w) s.cells)
      (current s r) := by
  simp only [bounded,run_mux,run_eqN,run_ltN,run_no,run_andB,run_orB,
    Addr.letter_eq,Addr.zero_eq,Addr.cap_eq,Addr.initial_eq,Addr.tail_eq,
    run_sub,run0,run1,run2,beq_iff_eq,join_scan s r h]
  rfl

/-- For an exterior interval try every first piece, including a
    singleton ray when a longer piece is also possible. -/
def piece (a : Addr false) (floor : Bool) : B false :=
  (eqN a.len 1 ⋏ ltN (a.letter 0) 2) ⋎
  (if floor then
    (eqN (a.letter (a.len-1)) 3 ⋏ a.initial.flip.cap ⋏ a.initial.flip.zero) ⋎
    (eqN (a.letter 0) 3 ⋏ a.tail.cap ⋏ a.tail.zero)
  else
    (eqN (a.letter (a.len-1)) 3 ⋏ a.initial.cap) ⋎
    (eqN (a.letter 0) 3 ⋏ a.tail.flip.cap))

theorem piece_eq (s : Frame) (a : Addr false) (p : Bool) :
    (piece a p).run s = Chart.piece (letters s.w) (Flat.equalEnds s.pref)
      (Flat.inside (span s.w) s.cells) p (a.atF s) := by
  cases p <;>
    simp only [piece,Bool.false_eq_true,ite_false,ite_true,run_andB,run_orB,
      run_eqN,run_ltN,Addr.letter_eq,Addr.cap_eq,Addr.zero_eq,Addr.flip_eq,
      Addr.initial_eq,Addr.tail_eq,run_sub,run0,run1,run2,run3] <;> rfl

def side (r p : Bool) : B true :=
  let a : Addr false := here r
  (eqN (.reg .j) 0) ⋎ .any (.reg .j)
    (piece (a.take (index+1)) p ⋏ (a.drop (index+1)).side p)

theorem side_eq (s : Frame) (r p : Bool) (h : s.j ≤ span s.w+1) :
    (side r p).run s = parts (letters s.w) (Flat.equalEnds s.pref)
      (Flat.inside (span s.w) s.cells) (Flat.outside (span s.w) s.cells p) p
      (current s r) := by
  rw [side,run_orB,run_eqN,run_any (.reg .j) _ s h]
  simp only [run_andB,piece_eq,Addr.side_eq,Addr.take_eq,Addr.drop_eq,run_add,run1]
  rfl

def triple (r : Bool) : N true :=
  .bit (bounded r) + 2 * .bit (side r false) + 4 * .bit (side r true)

theorem triple_eq (s : Frame) (r : Bool) (h : s.j ≤ span s.w+1) :
    (triple r).run s = (Flat.triple (Flat.solve (letters s.w)
      (Flat.equalEnds s.pref) (span s.w) s.cells (current s r))).val := by
  simp only [triple,run_add,run_mul,run_bit,cap_eq s r h,side_eq s r false h,
    side_eq s r true h,run2,run4]
  rfl

def cell : N true :=
  .mux (ltN Input.L (.reg .i + .reg .j)) 0 (triple false + 8*triple true)

theorem cell_eq (s : Frame) (h : s.j ≤ span s.w+1) :
    cell.run s =
      if s.i+s.j≤span s.w then
        (Flat.pack ⟨Flat.solve (letters s.w) (Flat.equalEnds s.pref)
            (span s.w) s.cells (current s false),
          Flat.solve (letters s.w) (Flat.equalEnds s.pref)
            (span s.w) s.cells (current s true)⟩).val
      else 0 := by
  rw [cell,run_mux,run_ltN,Input.size,run_add,run_reg,run_reg,run0,run_add,
    run_mul,run8,triple_eq _ _ h,triple_eq _ _ h]
  simp only [Reg.get,decide_eq_true_eq]
  split
  next a => rw [if_neg (by omega)]
  next a => rw [if_pos (by omega)];rfl

end Morgan.Chart.RAM.Rules
