import OpenSpin
import GateZero

/-! The signed pulse sum of a core starting at a positive step is zero. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

theorem Core.start_zero (c : r.Core) (a : Bool) : r.startCorrection a r.len=0 := by
  have t := c.boundary_count a a (.inl rfl)
  rw [rowCount,insideSum,show r.rowTerm a (r.wall 0 a) 0=0 by simp [rowTerm,bit],
    Int.sub_zero] at t
  rw [startCorrection,t,if_neg (by have := c.odd;omega),Int.add_zero]

theorem Core.finish_tally (c : r.Core) (a : Bool) :
    r.tally a r.len = r.chart.side 0 - r.rowTerm a (r.wall r.len a) 0 := by
  have t := c.boundary_count a a (.inr rfl)
  rw [rowCount,insideSum] at t
  rw [c.good.last_tally,c.side_total]
  omega

def closing (r : Road) (a : Bool) :=
  if r.wall 0 a<r.wall r.len a then r.chart.side 0 else -r.chart.side 0

theorem Core.open_spin (c : r.Core) (a : Bool) :
    total (r.spin a) r.len = r.closing a := by
  rw [c.good.spin_sum (Nat.le_refl _),c.start_zero,c.side_total,c.finish_tally,rowTerm,closing]
  unfold bit
  split <;> simp <;> omega

theorem Core.open_charge (c : r.Core) :
    flow (r.dir 0) r.word-turn r.word = r.closing false :=
  (first_total r r.len).symm.trans (c.open_spin false)

theorem Gate.spin (c : r.Gate) : total (r.spin false) r.len= -1 := by
  have q := within_wall c.door.nested false
  unfold lo hi at q
  rw [c.good.spin_sum (Nat.le_refl _),c.start_zero,c.side_total,c.finish_tally,rowTerm]
  have s : r.chart.side 0 = (if r.wall 0 true < r.wall 0 false then (1:Int) else -1) := by
    change (if r.dir 0=r.face 0 then (1:Int) else -1)=_
    simp [face,c.plus]
  rw [s]
  unfold bit
  (repeat' split) <;> simp <;> omega

theorem Gate.grade_one (c : r.Gate) : turn r.word=1 := by
  have q := c.grade
  have f : r.dir r.len=false := by
    rw [← Nat.sub_add_cancel c.ends.1]
    exact c.ends.2.symm.trans c.pair.pair.2.1.2
  simp only [grade,base,c.plus,f,if_true,Bool.false_eq_true,if_false] at q
  omega

theorem Gate.flow_zero (c : r.Gate) : flow (r.dir 0) r.word=0 := by
  have t := (first_total r r.len).symm.trans c.spin
  change flow (r.dir 0) r.word-turn r.word= -1 at t
  rw [c.grade_one] at t
  omega

#print axioms Gate.flow_zero

end Morgan.Bank.Road
