import RAMCode

/-!
# Decoding the original bit word with straight-line operations

The formulas read a constant number of bits, including for a corner
on the return half of the perimeter. No string search is a primitive.
-/
namespace Morgan.Chart.RAM
open Packed ThreeRows.Bounded.Bits

abbrev N (c : Bool) := Expr c Nat
abbrev B (c : Bool) := Expr c Bool

namespace Expr
variable {c : Bool}

instance (n : Nat) : OfNat (N c) n where ofNat := .lit n
instance : Add (N c) where add := .op .add
instance : Sub (N c) where sub := .op .sub
instance : Mul (N c) where mul := .op .mul
instance : Div (N c) where div := .op .div
instance : Mod (N c) where mod := .op .mod

def yes : B c := .test 1
def no : B c := .test 0
def andB (a b : B c) : B c := .mux a b no
def orB (a b : B c) : B c := .mux a yes b
def notB (a : B c) : B c := .mux a no yes
def eqN (a b : N c) : B c := .test (.op .eq a b)
def ltN (a b : N c) : B c := .test (.op .lt a b)
def branchN (t x y : N c) : N c := .mux (.test t) x y

@[simp] theorem run_lit (s : Frame) (n : Nat) :
    (Expr.lit (b:=c) n).run s = n := rfl
@[simp] theorem run0 (s : Frame) : (0 : N c).run s = 0 := rfl
@[simp] theorem run1 (s : Frame) : (1 : N c).run s = 1 := rfl
@[simp] theorem run2 (s : Frame) : (2 : N c).run s = 2 := rfl
@[simp] theorem run3 (s : Frame) : (3 : N c).run s = 3 := rfl
@[simp] theorem run4 (s : Frame) : (4 : N c).run s = 4 := rfl
@[simp] theorem run8 (s : Frame) : (8 : N c).run s = 8 := rfl
@[simp] theorem run_add (s : Frame) (x y : N c) :
    (x+y).run s = x.run s + y.run s := rfl
@[simp] theorem run_sub (s : Frame) (x y : N c) :
    (x-y).run s = x.run s - y.run s := rfl
@[simp] theorem run_mul (s : Frame) (x y : N c) :
    (x*y).run s = x.run s * y.run s := rfl
@[simp] theorem run_div (s : Frame) (x y : N c) :
    (x/y).run s = x.run s / y.run s := rfl
@[simp] theorem run_mod (s : Frame) (x y : N c) :
    (x%y).run s = x.run s % y.run s := rfl
@[simp] theorem run_mux {α : Type} (s : Frame) (t : B c) (x y : Expr c α) :
    (mux t x y).run s = if t.run s then x.run s else y.run s := rfl
@[simp] theorem run_bit (s : Frame) (t : B c) :
    (bit t).run s = (t.run s).toNat := rfl
@[simp] theorem run_read (s : Frame) (f : Bank) (x : N c) :
    (read f x).run s = f.get s (x.run s) := rfl
@[simp] theorem run_pos (s : Frame) : (pos (b:=c)).run s = s.pos := rfl
@[simp] theorem run_reg (s : Frame) (r : Reg) : (reg (b:=c) r).run s = r.get s := rfl

@[simp] theorem run_yes (s : Frame) : (yes (c:=c)).run s = true := rfl
@[simp] theorem run_no (s : Frame) : (no (c:=c)).run s = false := rfl
@[simp] theorem run_andB (s : Frame) (x y : B c) :
    (andB x y).run s = (x.run s && y.run s) := by
  rw [andB,run_mux,run_no]
  cases x.run s <;> rfl
@[simp] theorem run_orB (s : Frame) (x y : B c) :
    (orB x y).run s = (x.run s || y.run s) := by
  rw [orB,run_mux,run_yes]
  cases x.run s <;> rfl
@[simp] theorem run_notB (s : Frame) (x : B c) :
    (notB x).run s = !x.run s := by
  rw [notB,run_mux,run_no,run_yes]
  cases x.run s <;> rfl

@[simp] theorem run_eqN (s : Frame) (x y : N c) :
    (eqN x y).run s = (x.run s == y.run s) := by
  change ((if x.run s = y.run s then 1 else 0 : Nat) != 0) = _
  by_cases h : x.run s = y.run s <;> simp [h]
@[simp] theorem run_ltN (s : Frame) (x y : N c) :
    (ltN x y).run s = decide (x.run s < y.run s) := by
  change ((if x.run s < y.run s then 1 else 0 : Nat) != 0) = _
  by_cases h : x.run s < y.run s <;> simp [h]

theorem run_any (n : N false) (f : B false) (s : Frame)
    (h : n.run s ≤ span s.w+1) :
    (Expr.any n f).run s = scan (n.run s) (fun k => f.run (s.atIndex k)) := by
  change scan (min (n.run s) _) _ = _
  rw [Nat.min_eq_left h]
  rfl

end Expr

open Expr
namespace Input
variable {c : Bool}

def n : N c := (.reg .size + 2)/3
def m : N c := 2*n
def L : N c := 2*m
def middle (j : N c) : N c :=
  .read .input (branchN (.op .lt (j+1) n) (2*j+1) (2*j))
def top (j : N c) : N c := .read .input (2*j)
def bottom (j : N c) : N c := .read .input (m-1+j)
def localBit (j : N c) : N c :=
  .op .eq ((top j+bottom j+middle j+middle (j+1))%2) 1
def right (r : N c) : N c :=
  branchN (.op .lt r n) (.op .eq (middle r) (middle 0))
    (1 - .op .eq (middle (m-1-r)) (middle 0))
def token (r : N c) : N c :=
  let j := branchN (.op .lt r n) r (m-r)
  let east : N c := .op .eq (top (j-1)) (middle (j-1))
  let convex : N c := .op .eq east (right (j-1))
  let inner : N c := .op .eq (.op .lt r n) convex
  branchN (.op .eq r 0 + .op .eq r n) 3
    (branchN (.op .eq (middle (j-1)) (middle j)) east (3-inner))
def letter (r : N c) : N c := token (r%m)

@[simp] theorem width (s : Frame) : (n (c:=c)).run s = columns s.w := rfl
@[simp] theorem perimeter (s : Frame) : (m (c:=c)).run s = 2*columns s.w := rfl
@[simp] theorem size (s : Frame) : (L (c:=c)).run s = span s.w := rfl

private theorem cond (s : Frame) (p x y : N c) :
    (branchN p x y).run s = br (p.run s) (x.run s) (y.run s) := by
  change (if p.run s != 0 then x.run s else y.run s) = _
  by_cases h : p.run s = 0 <;> simp [h,br]

private theorem midRead (s : Frame) (j : N c) : (middle j).run s = mid s.w (j.run s) := by
  rw [middle,run_read,cond]
  rfl

private theorem eq (s : Frame) (x y : N c) :
    (op .eq x y).run s = same (x.run s) (y.run s) := rfl
private theorem lt (s : Frame) (x y : N c) :
    (op .lt x y).run s = less (x.run s) (y.run s) := rfl
private theorem topRead (s : Frame) (j : N c) :
    (top j).run s = north s.w (j.run s) := rfl
private theorem botRead (s : Frame) (j : N c) :
    (bottom j).run s = south s.w (j.run s) := rfl

theorem parity (s : Frame) (j : N c) :
    (localBit j).run s = vertex s.w (j.run s) := by
  simp only [localBit,eq,run_mod,run_add,topRead,botRead,midRead,run0,run1,run2,run3,vertex]

theorem direction (s : Frame) (r : N c) :
    (right r).run s = go s.w (r.run s) := by
  simp only [right,cond,eq,lt,midRead,run_sub,run0,run1,run2,run3,width,perimeter,go]

theorem mark (s : Frame) (r : N c) :
    (token r).run s = symbol s.w (r.run s) := by
  simp only [token,cond,eq,lt,run_add,run_sub,midRead,topRead,direction,
    run0,run1,run2,run3,width,perimeter,symbol]

@[simp] theorem tape (s : Frame) (r : N c) :
    (letter r).run s = letters s.w (r.run s) := by
  rw [letter,mark];rfl

end Input
end Morgan.Chart.RAM
