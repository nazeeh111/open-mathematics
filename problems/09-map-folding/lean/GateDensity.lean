import GateRows
import GateSpan

/-! Opposite-wall counts recover the signed covering count on the lower side of a column. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def lowerDensity (r : Road) (i : Nat) := insideSum (r.around i) r.len - r.base i

theorem side_times_face (r : Road) (i : Nat) :
    r.orientWall i * r.chart.side i = r.shade i := by
  change (if r.face i then (1:Int) else -1) *
    (if r.dir i = r.face i then (1:Int) else -1) = _
  unfold shade
  cases r.dir i <;> cases r.face i <;> decide

theorem Good.cross_bit (g : r.Good) (l : i≤r.len) :
    bit (r.wall i true) (r.wall i false) - bit (r.wall i false) (r.wall i true) =
      r.orientWall i := by
  have := g.ne (a:=false) (b:=true) l l (.inr (by decide))
  unfold bit orientWall face
  by_cases h : r.wall i true < r.wall i false
  · simp [h,show ¬ r.wall i false < r.wall i true by omega]
  simp [h,show r.wall i false < r.wall i true by omega]

theorem Good.row_difference (g : r.Good) (l : i≤r.len) (m : j≤r.len) :
    r.rowTerm true (r.wall i false) j - r.rowTerm false (r.wall i true) j =
      (r.around i j + r.orientWall i * r.containedPhase i j) +
        (if j=i then r.shade i else 0) := by
  unfold rowTerm
  rw [← Int.mul_sub]
  by_cases h : j=i
  · subst j
    have t : ¬r.contains i i := fun w => Nat.lt_irrefl _ w.1
    rw [g.cross_bit l,Int.mul_comm,side_times_face,off_shadow t,phase_out t,Int.mul_zero,
      if_pos rfl,Int.add_zero,Int.zero_add]
  have x := g.ne (a:=false) (b:=false) m l (.inl h)
  have y := g.ne (a:=false) (b:=true) m l (.inl h)
  have d : bit (r.wall j true) (r.wall i false) - bit (r.wall j false) (r.wall i true) =
      -r.chart.probe j i - r.chart.probe i j := by
    simp only [Board.probe,chart,bit]
    (repeat' split) <;> omega
  rw [d,Int.mul_sub,Int.mul_neg,g.term m l h,Int.neg_neg,if_neg h,Int.add_zero]
  rcases g.probe l m (Ne.symm h) with ⟨v,t⟩|⟨v,t⟩
  · rw [t,Int.mul_neg,phase_in v,Int.mul_comm (r.orientWall i)];omega
  rw [t,phase_out v,Int.mul_zero,Int.mul_zero];omega

theorem inside_add (f g : Nat → Int) (n : Nat) :
    insideSum (fun i => f i + g i) n=insideSum f n + insideSum g n := by
  unfold insideSum
  simp only [total_plus];omega

theorem inside_diff (f g : Nat → Int) (n : Nat) :
    insideSum (fun i => f i - g i) n=insideSum f n - insideSum g n := by
  unfold insideSum
  simp only [total_difference];omega

theorem inside_scale (f : Nat → Int) (c : Int) (n : Nat) :
    insideSum (fun i => c*f i) n=c*insideSum f n := by
  unfold insideSum
  rw [total_scale,Int.mul_sub]

theorem Good.relative_count (g : r.Good) (u : 0<i) (l : i<r.len) :
    r.oppositeCount i false - r.oppositeCount i true =
      insideSum (r.around i) r.len + r.orientWall i*r.interiorPhase i + r.shade i := by
  change insideSum (r.rowTerm true (r.wall i false)) r.len -
    insideSum (r.rowTerm false (r.wall i true)) r.len = _
  rw [← inside_diff,inside_same (by omega) (fun _ _ h =>
    g.row_difference (Nat.le_of_lt l) (Nat.le_of_lt h)),inside_add,inside_add,inside_scale]
  have e : insideSum (fun j => if j=i then r.shade i else 0) r.len = r.shade i := by
    unfold insideSum
    rw [total_one l (fun _ _ f => if_neg f)]
    simp [show 0≠i by omega]
  rw [e];rfl

theorem Core.density (c : r.Core) (l : i+1<r.len) (s : r.straight i) :
    r.oppositeCount (i+1) false - r.oppositeCount (i+1) true = r.lowerDensity (i+1) := by
  rw [c.good.relative_count (by omega) l,c.phase l s,lowerDensity]
  by_cases h : r.dir (i+1)=true
  · rw [if_pos h,Int.mul_neg,side_times_face,base,if_pos h]
    omega
  rw [if_neg h,Int.mul_zero,shade,base,if_neg h,if_neg h];omega

end Morgan.Bank.Road
