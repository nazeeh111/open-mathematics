import RAMWidth
import RAMRules
import RAMPasses

/-!
# Program and address space

A program gives five finite instruction trees. The controller computes
the dimensions from the input length, scans the input, writes the prefix
array, fills consecutive chart rows, then tests the first cuts. A row
reads only the preceding rows. Pending entries are written in increasing
order and exposed by advancing a boundary, without copying a row.

`clip` acts on individual arithmetic instructions. The unbounded version
uses the identity. The bounded version uses reduction modulo a power of
two. The controller's own indices and lengths are bounded separately.
-/
namespace Morgan.Chart.RAM
open ThreeRows.Bounded.Bits Packed

def m (w : Word) := 2*columns w

def offset (w : Word) : Flat.Code (span w) := ⟨span w,by omega⟩

def frame (w : Word) (v : Array (Flat.Code (span w))) (q : Flat.Memory)
    (i j : Nat) : Frame :=
  ⟨w,v,q,true,offset w,i,j,0⟩

structure Cursor (w : Word) where
  pos : Bool
  value : Flat.Code (span w)
  stored : Array (Flat.Code (span w))

def Cursor.frame {w : Word} (a : Cursor w) (i : Nat) : Frame :=
  ⟨w,a.stored,#[],a.pos,a.value,i,0,0⟩

theorem dim (w : Word) : m w ≤ span w ∧ span w ≤ 4*(w.size+1) := by
  exact ⟨by unfold m span;omega,span_le w⟩

theorem frame_room (w : Word) (v q) {i j : Nat}
    (a : i ≤ span w) (b : j ≤ span w) :
    Window (frame w v q i j) := ⟨a,b,Nat.zero_le _⟩

theorem cursor_room {w : Word} (v : Cursor w) {i : Nat} (a : i ≤ span w) :
    Window (v.frame i) := ⟨a,Nat.zero_le _,Nat.zero_le _⟩

structure Program where
  check : B true
  sign : B false
  update : N false
  cell : N true
  cut : B true

def parser : Program :=
  ⟨Passes.localOK,Passes.advance,Passes.update,Rules.cell,Passes.first⟩

namespace Program

def narrow (k x : Nat) : Fin (k+1) := ⟨x%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem narrow_val {k : Nat} (x : Fin (k+1)) : narrow k x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- Compute d+1 biased sums, beginning with the empty prefix. -/
def sums (p : Program) (clip : Nat → Nat) (w : Word) : Nat → Cursor w
  | 0 => ⟨true,offset w,#[offset w]⟩
  | d+1 =>
    let a := p.sums clip w d
    let s := a.frame d
    let b : Flat.Code (span w) :=
      narrow (2*span w) (p.update.eval clip s)
    ⟨p.sign.eval clip s,b,a.stored.push b⟩

/-- Append one entry at a time. The original prefix q remains visible
    to chart reads until the row is finished. -/
def append (q : Flat.Memory) (write : Nat → Flat.Cell) : Nat → Flat.Memory
  | 0 => q
  | i+1 => (append q write i).push (write i)

def table (p : Program) (clip : Nat → Nat) (w : Word)
    (v : Array (Flat.Code (span w))) : Nat → Flat.Memory
  | 0 => #[]
  | j+1 =>
    let q := p.table clip w v j
    let write := fun i =>
      narrow 63 (p.cell.eval clip (frame w v q i j))
    append q write (span w+1)

def run (p : Program) (clip : Nat → Nat) (w : Word) : Bool :=
  if p.check.eval clip (frame w #[] #[] 0 0) then
    let v := (p.sums clip w (span w)).stored
    let q := p.table clip w v (m w)
    scan (m w) fun i => p.cut.eval clip (frame w v q i 0)
  else false

/-- One bound for the controller and the five instruction trees. -/
def peak (p : Program) : Bound :=
  Bound.join ⟨64,2⟩ (p.check.peak.join (p.sign.peak.join
    (p.update.peak.join (p.cell.peak.join p.cut.peak))))

def bits (p : Program) (w : Word) :=
  p.peak.a.log2+1+((w.size+1).log2+1)*p.peak.d

def finite (p : Program) (w : Word) := p.run (Expr.clip (p.bits w)) w

theorem sums_size (p : Program) (r : Nat → Nat) (w : Word) (d : Nat) :
    (p.sums r w d).stored.size=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sums,Array.size_push,ih]

theorem append_size (q : Flat.Memory) (f : Nat → Flat.Cell) (i : Nat) :
    (append q f i).size=q.size+i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [append,Array.size_push,ih,Nat.add_assoc]

theorem table_size (p : Program) (r : Nat → Nat) (w : Word) (v) (j : Nat) :
    (p.table r w v j).size=j*(span w+1) := by
  induction j with
  | zero => simp [table]
  | succ j ih => simp only [table,append_size,ih,Nat.succ_mul]

/-- Contiguous prefix and chart segments. An append writes one
    fresh address. All earlier words remain in place. -/
def capacity (w : Word) := (m w+1)*(span w+1)

theorem capacity_bound (w : Word) : capacity w ≤ 15*(w.size+1)^2 := by
  have h : m w+1 ≤ 3*(w.size+1) := by unfold m Packed.columns;omega
  have j : span w+1 ≤ 5*(w.size+1) := by unfold span Packed.columns;omega
  have t := Nat.mul_le_mul h j
  rwa [Nat.mul_mul_mul_comm,←Nat.pow_two] at t

end Program
end Morgan.Chart.RAM
