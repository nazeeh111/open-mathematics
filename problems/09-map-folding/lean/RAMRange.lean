import RAMCode

/-!
# A size check for every arithmetic instruction

Write S for one plus the bit length. A pair (a,d) bounds a value by
a*S^d. The check computes one such bound for the result and another
for the largest intermediate. In particular a read at a quadratic
address can return a single bit, used in a later product.
-/
namespace Morgan.Chart.RAM

structure Bound where
  a : Nat
  d : Nat
  deriving Repr

namespace Bound

def atSize (p : Bound) (S : Nat) := p.a*S^p.d

def join (p q : Bound) : Bound := ⟨max p.a q.a,max p.d q.d⟩
def plus (p q : Bound) : Bound := ⟨p.a+q.a,max p.d q.d⟩
def times (p q : Bound) : Bound := ⟨p.a*q.a,p.d+q.d⟩

def bit : Bound := ⟨1,0⟩
def word : Bound := ⟨8,1⟩

def result (f : Op) (p q : Bound) : Bound :=
  match f with
  | .add => plus p q
  | .mul => times p q
  | .eq | .lt => bit
  | .sub | .div | .mod => p

def reg : Reg → Bound
  | .size => ⟨1,1⟩
  | _ => word

def read : Bank → Bound
  | .input => bit
  | .sums => word
  | .table => ⟨63,0⟩

end Bound

namespace Expr
open Bound

def result : {c : Bool} → {α : Type} → Expr c α → Bound
  | _,_,.lit n => ⟨n,0⟩
  | _,_,.reg r => Bound.reg r
  | _,_,.read r _ => Bound.read r
  | _,_,.op f x y => Bound.result f x.result y.result
  | _,_,.mux _ x y => x.result.join y.result
  | _,_,.pos | _,_,.test _ | _,_,.bit _ | _,_,.any _ _ => Bound.bit

def peak : {c : Bool} → {α : Type} → Expr c α → Bound
  | _,_,.lit n => ⟨n,0⟩
  | _,_,.reg r => Bound.reg r
  | _,_,.pos => Bound.bit
  | _,_,.read f i => (Bound.read f).join i.peak
  | _,_,.op f x y => (Bound.result f x.result y.result).join (x.peak.join y.peak)
  | _,_,.test x => Bound.bit.join x.peak
  | _,_,.bit x => Bound.bit.join x.peak
  | _,_,.mux t x y => t.peak.join (x.peak.join y.peak)
  | _,_,.any n f => Bound.bit.join (n.peak.join f.peak)

end Expr

/-! ## Bounds on results and on the input registers -/

open ThreeRows.Bounded.Bits

namespace Bound

variable {x y S : Nat} {p q : Bound}

theorem mono (h : 0<S) (a : p.a≤q.a) (d : p.d≤q.d) :
    p.atSize S ≤ q.atSize S :=
  Nat.mul_le_mul a (Nat.pow_le_pow_right h d)

theorem left (h : 0<S) (p q : Bound) : p.atSize S ≤ (p.join q).atSize S := by
  exact mono h (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem right (h : 0<S) (p q : Bound) : q.atSize S ≤ (p.join q).atSize S := by
  exact mono h (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem plus_bound (h : 0<S) (u : x≤p.atSize S) (v : y≤q.atSize S) :
    x+y ≤ (p.plus q).atSize S := by
  simp only [plus,atSize,Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (Nat.le_max_left _ _))))
    (Nat.le_trans v (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (Nat.le_max_right _ _))))

theorem times_bound (u : x≤p.atSize S) (v : y≤q.atSize S) :
    x*y ≤ (p.times q).atSize S := by
  apply Nat.le_trans (Nat.mul_le_mul u v)
  simp only [times,atSize,Nat.pow_add]
  rw [Nat.mul_mul_mul_comm]
  exact Nat.le_refl _

theorem op_bound (h : 0<S) (f : Op) (u : x≤p.atSize S) (v : y≤q.atSize S) :
    f.act x y ≤ (result f p q).atSize S := by
  cases f
  · exact plus_bound h u v
  · exact Nat.le_trans (Nat.sub_le _ _) u
  · exact times_bound u v
  · exact Nat.le_trans (Nat.div_le_self _ _) u
  · exact Nat.le_trans (Nat.mod_le _ _) u
  · simp only [ThreeRows.Bounded.Op.act,result,bit,atSize,Nat.pow_zero,Nat.mul_one]
    split <;> omega
  simp only [ThreeRows.Bounded.Op.act,result,bit,atSize,Nat.pow_zero,Nat.mul_one]
  split <;> omega

end Bound

structure Window (s : Frame) : Prop where
  i : s.i ≤ span s.w
  j : s.j ≤ span s.w
  k : s.k ≤ span s.w

theorem Window.index {s : Frame} (h : Window s) {k : Nat} (v : k ≤ span s.w) :
    Window (s.atIndex k) := ⟨h.i,h.j,v⟩

theorem span_le (w : Word) : span w ≤ 4*(w.size+1) := by
  unfold span Packed.columns
  omega

theorem Reg.small {s : Frame} (h : Window s) (r : Reg) :
    r.get s ≤ (Bound.reg r).atSize (s.w.size+1) := by
  have i := h.i
  have j := h.j
  have k := h.k
  have a := s.value.isLt
  have b := span_le s.w
  cases r <;> simp only [get,Bound.reg,Bound.atSize,Nat.pow_one,Bound.word,Nat.one_mul] <;> omega

theorem Bank.small (s : Frame) (r : Bank) (i : Nat) :
    r.get s i ≤ (Bound.read r).atSize (s.w.size+1) := by
  cases r
  · simpa [get,Bound.read,Bound.bit,Bound.atSize] using binary s.w i
  · have a := (Flat.value s.pref i).isLt
    have b := span_le s.w
    simp only [get,Bound.read,Bound.word,Bound.atSize,Nat.pow_one]
    omega
  have a := (s.cells[i]?.getD 0).isLt
  simp only [get,Bound.read,Bound.atSize,Nat.pow_zero,Nat.mul_one]
  omega

end Morgan.Chart.RAM
