import RAMInput

/-!
# Address arithmetic in the doubled tape and the flat chart

Orientation and the choice of the three tests are constant in each
instruction tree. Only the start and length depend on the registers.
-/
namespace Morgan.Chart.RAM
open Expr

structure Addr (c : Bool) where
  lo : N c
  len : N c
  back : Bool

namespace Addr
variable {c : Bool}

def atF (a : Addr c) (s : Frame) : Slice := ⟨a.lo.run s,a.len.run s,a.back⟩

def flip (a : Addr c) : Addr c := {a with back := !a.back}
def take (a : Addr c) (k : N c) : Addr c :=
  ⟨if a.back then a.lo+a.len-k else a.lo,k,a.back⟩
def drop (a : Addr c) (k : N c) : Addr c :=
  ⟨if a.back then a.lo else a.lo+k,a.len-k,a.back⟩
def initial (a : Addr c) := a.take (a.len-1)
def tail (a : Addr c) := a.drop 1

def letter (a : Addr c) (k : N c) :=
  Input.letter (if a.back then a.lo+a.len-1-k else a.lo+k)

def zero (a : Addr c) : B c :=
  eqN (.read .sums a.lo) (.read .sums (a.lo+a.len))

def byte (a : Addr c) : N c :=
  .mux (ltN Input.L a.lo) 0 (.read .table (a.len*(Input.L+1)+a.lo))

def group (a : Addr c) : N c := if a.back then a.byte/8 else a.byte%8

def cap (a : Addr c) := eqN (a.group%2) 1
def side (a : Addr c) (floor : Bool) :=
  if floor then eqN (a.group/4%2) 1 else eqN (a.group/2%2) 1

@[simp] theorem flip_eq (a : Addr c) (s : Frame) : a.flip.atF s = (a.atF s).flip := rfl
@[simp] theorem take_eq (a : Addr c) (k : N c) (s : Frame) :
    (a.take k).atF s = (a.atF s).take (k.run s) := by
  rcases a with ⟨l,d,b⟩
  cases b <;> rfl
@[simp] theorem drop_eq (a : Addr c) (k : N c) (s : Frame) :
    (a.drop k).atF s = (a.atF s).drop (k.run s) := by
  rcases a with ⟨l,d,b⟩
  cases b <;> rfl
@[simp] theorem initial_eq (a : Addr c) (s : Frame) :
    a.initial.atF s = (a.atF s).init := by rw [initial,take_eq];rfl
@[simp] theorem tail_eq (a : Addr c) (s : Frame) :
    a.tail.atF s = (a.atF s).tail := by rw [tail,drop_eq];rfl
@[simp] theorem letter_eq (a : Addr c) (k : N c) (s : Frame) :
    (a.letter k).run s = (a.atF s).letter (letters s.w) (k.run s) := by
  rw [letter,Input.tape]
  rcases a with ⟨l,d,b⟩
  cases b <;> rfl
@[simp] theorem zero_eq (a : Addr c) (s : Frame) :
    a.zero.run s = Flat.equalEnds s.pref (a.atF s) := by
  rw [zero,run_eqN,run_read,run_read,Flat.equalEnds]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,Fin.ext_iff]
  rfl

private theorem decode (a : Addr c) (s : Frame) :
    Flat.flags (a.group.run s) = Flat.lookup (span s.w) s.cells (a.atF s) := by
  have b : a.byte.run s =
      if a.lo.run s ≤ span s.w then
        (s.cells[Flat.address (span s.w) (a.len.run s) (a.lo.run s)]?.getD 0).val
      else 0 := by
    rw [byte,run_mux,run_ltN,Input.size,run0,run_read]
    by_cases h : a.lo.run s ≤ span s.w
    · rw [if_neg (by simp;omega),if_pos h];rfl
    rw [if_pos (by simp;omega),if_neg h]
  rw [group,Flat.lookup,Flat.read]
  simp only [atF]
  cases h : a.back <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,
    run_div,run_mod,run8,b] <;> split <;> rfl

@[simp] theorem cap_eq (a : Addr c) (s : Frame) :
    a.cap.run s = Flat.inside (span s.w) s.cells (a.atF s) := by
  rw [cap,run_eqN,Flat.inside,←decode]
  rfl

@[simp] theorem side_eq (a : Addr c) (p : Bool) (s : Frame) :
    (a.side p).run s = Flat.outside (span s.w) s.cells p (a.atF s) := by
  rw [side,Flat.outside,←decode]
  cases p <;> simp only [Bool.false_eq_true,ite_false,ite_true,run_eqN] <;> rfl

end Addr
end Morgan.Chart.RAM
