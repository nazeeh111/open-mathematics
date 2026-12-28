import TerminalMask

/-! The two X walls of an even straight step contribute a signed
difference to the terminal count. On each branch originating at the
terminal family this is a fixed multiple of the charge. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m : Nat}

def oppositeMask (r : Road) (i : Nat) :=
  bit (r.wall i true) (r.wall 0 false) - bit (r.wall i true) (r.wall r.len false)

open Classical in
noncomputable def terminalFactor (r : Road) (p i : Nat) : Int :=
  if r.Direct p i then r.travel i * (r.oppositeMask i-r.oppositeMask (i+1)) else 0

theorem factor_off (z : ¬r.Direct p i) : r.terminalFactor p i=0 := if_neg z

theorem Roof.branch_value (h : r.Roof p m) (c : r.Core)
    (b : i<r.len) (a : r.Direct p i) (l : k<r.len) (d : r.transit i k) :
    r.shiftTerm 0 r.len k+r.shiftTerm 0 r.len (k+1)=r.terminalFactor p i*r.signal i k := by
  have s := c.good.child h.within b h.pulse a.1.2
  have left {z : Nat} (v : r.contains i z) := h.inner_wall c.good a.1 b (y:=i) (.inl rfl) v
  have right {z : Nat} (v : r.contains (i+1) z) := h.inner_wall c.good a.1 b (y:=i+1) (.inr rfl) v
  rw [shift_mask,shift_mask,c.good.side_drop l,terminalFactor,if_pos a,signal_on d]
  rw [Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub,Int.mul_comm (r.chart.side k)]
  rcases d.2 with ⟨x,y⟩|⟨x,y⟩
  · rw [left x,right y]
    have align := c.good.align b l s x y
    unfold oppositeMask travel weight
    by_cases w : r.wall i false<r.wall (i+1) false <;> simp [align,w,Int.neg_mul,Int.mul_neg]
  rw [left x,right y]
  have align := c.good.anti b l s x y
  unfold oppositeMask travel weight
  rw [show ∀ a b : Int, b-a= -(a-b) from fun _ _ => by omega]
  by_cases w : r.wall i false<r.wall (i+1) false <;> simp [align,w,Int.neg_mul,Int.mul_neg]

theorem Roof.no_separation (h : r.Roof p m) (c : r.Core)
    (l : 0<k) (u : k+1<r.len) (f : k%2=0) (d : r.clearOf k p) :
    r.shiftTerm 0 r.len k+r.shiftTerm 0 r.len (k+1)=0 := by
  apply c.good.shift_pair (by omega) (Nat.zero_le _) (Nat.le_refl _)
    (by omega) (by omega) (by omega) (by omega)
  have t := h.even.trans f.symm
  have b := c.ends.1
  have x := (c.good.faceTogether (a:=false) (b:=false) h.within b
    (by omega : k<r.len) h.pulse t d h.left.path).1
  have y := (c.good.faceTogether (a:=false) (b:=false) h.within
    (by omega : r.len-1<r.len) (by omega : k<r.len) h.pulse t d h.right.path).2
  rw [Nat.sub_add_cancel b] at y
  exact x.symm.trans y

#print axioms Roof.branch_value

end Morgan.Bank.Road
