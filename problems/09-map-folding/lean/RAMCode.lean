import FlatChart

/-!
# Fixed word instructions for the interval test

An expression is a finite tree over three arrays and a constant register
file. An index scan can occur only in a block of type `Expr true`. The
index bound and the body are straight-line code. Neither an instruction
nor a loop body can call an arbitrary function of the input.

The ordinary interpreter uses natural numbers. The bounded interpreter
clips arithmetic results to a fixed word width. A later theorem proves
agreement, including at intermediate instructions.
-/
namespace Morgan.Chart.RAM
open ThreeRows.Bounded.Bits
open Packed

def span (w : Word) := 2*(2*columns w)

structure Frame where
  w : Word
  pref : Array (Flat.Code (span w))
  cells : Flat.Memory
  pos : Bool
  value : Flat.Code (span w)
  i : Nat
  j : Nat
  k : Nat

def Frame.atIndex (s : Frame) (k : Nat) : Frame := {s with k}

inductive Reg
  | size | i | j | k | value

def Reg.get (s : Frame) : Reg → Nat
  | .size => s.w.size
  | .i => s.i
  | .j => s.j
  | .k => s.k
  | .value => s.value.val

inductive Bank
  | input | sums | table

/-- A read is range checked. Missing input bits or chart entries give
    zero. A missing sum gives the code of zero, namely the bias. -/
def Bank.get (s : Frame) (i : Nat) : Bank → Nat
  | .input => digit s.w i
  | .sums => (Flat.value s.pref i).val
  | .table => (s.cells[i]?.getD 0).val

abbrev Op := ThreeRows.Bounded.Op

inductive Expr : Bool → Type → Type 1
  | lit {b} (a : Nat) : Expr b Nat
  | reg {b} (r : Reg) : Expr b Nat
  | pos {b} : Expr b Bool
  | read {b} (f : Bank) (i : Expr b Nat) : Expr b Nat
  | op {b} (f : Op) (x y : Expr b Nat) : Expr b Nat
  | test {b} (x : Expr b Nat) : Expr b Bool
  | bit {b} (x : Expr b Bool) : Expr b Nat
  | mux {b α} (t : Expr b Bool) (x y : Expr b α) : Expr b α
  | any (n : Expr false Nat) (f : Expr false Bool) : Expr true Bool

namespace Expr
variable {b : Bool} {α : Type}

/-- The only arithmetic primitives are addition, truncated subtraction,
    product, quotient, remainder and comparisons. The convention on
    divisor zero is Lean's (quotient zero, remainder the dividend). -/
def eval (clip : Nat → Nat) : {b : Bool} → {α : Type} → Expr b α → Frame → α
  | _,_,.lit a,_ => clip a
  | _,_,.reg r,s => r.get s
  | _,_,.pos,s => s.pos
  | _,_,.read f i,s => f.get s (eval clip i s)
  | _,_,.op f x y,s => clip (f.act (eval clip x s) (eval clip y s))
  | _,_,.test x,s => eval clip x s != 0
  | _,_,.bit x,s => (eval clip x s).toNat
  | _,_,.mux t x y,s => if eval clip t s then eval clip x s else eval clip y s
  | _,_,.any n f,s =>
      scan (min (eval clip n s) (span s.w+1)) (fun k => eval clip f (s.atIndex k))

def run (x : Expr b α) (s : Frame) := eval id x s

/-! A unit for each literal, register, arithmetic instruction or array
read. Both inputs of a multiplexer are evaluated. A scan starts a zero
accumulator and runs a fixed schedule of L+1 iterations, keeping a hit
only below the supplied limit. Each round pays for the test, mask, OR,
and index advance. -/
def ticks (L : Nat) : {b : Bool} → {α : Type} → Expr b α → Nat
  | _,_,.lit _ => 1
  | _,_,.reg _ => 1
  | _,_,.pos => 1
  | _,_,.read _ x => ticks L x + 1
  | _,_,.op _ x y => ticks L x + ticks L y + 1
  | _,_,.test x => ticks L x + 1
  | _,_,.bit x => ticks L x + 1
  | _,_,.mux t x y => ticks L t + ticks L x + ticks L y + 1
  | _,_,.any n f => ticks L n + 2 + (L+1)*(ticks L f + 4)

theorem straight (x : Expr false α) (L : Nat) : x.ticks L = x.ticks 0 := by
  suffices ∀ {c : Bool} {γ : Type} (y : Expr c γ), c=false → y.ticks L = y.ticks 0 from this x rfl
  intro c γ y
  induction y <;> intro h <;> simp_all [ticks]

theorem linear (x : Expr b α) (L : Nat) : x.ticks L ≤ (L+1)*x.ticks 0 := by
  induction x with
  | any n f =>
    rw [ticks,ticks,straight n L,straight f L]
    simp only [Nat.zero_add,Nat.one_mul,Nat.mul_add]
    have a := Nat.le_mul_of_pos_left (n.ticks 0) (show 0<L+1 by omega)
    omega
  | _ => simp only [ticks,Nat.mul_add,Nat.mul_one];omega

end Expr
end Morgan.Chart.RAM
