import GateFlow
import WindowAlternative

/-! Endpoint corrections for a path of odd length. The signed counts are taken in the open interval of columns. The path need not be active. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- Add the two counts, using the wall of the same row at both ends. -/
def probes (r : Road) (a : Bool) :=
  r.rowCount a (r.wall 0 a) + r.rowCount a (r.wall r.len a)

theorem Good.odd_total (g : r.Good) (h : r.len%2=1) :
    total r.chart.side r.len = r.chart.side 0 := by
  have t := balance_tip (f:=r.chart.side) (g:=fun _ => 0) (n:=r.len)
    (by
      intro k l _
      rw [g.side_drop (show k<r.len by omega)]
      simp only [Int.add_zero]; omega)
  rw [t,if_neg (by omega),total_nil (f:=fun _ => 0) (fun _ _ => rfl),
    Int.sub_zero,Int.zero_add]

/-- The terms omitted from a closed row calculation. -/
theorem Good.spin_endpoints (g : r.Good) (h : r.len%2=1) (a : Bool) :
    total (r.spin a) r.len = r.closing a + 2 * r.probes a := by
  rw [g.spin_sum (Nat.le_refl _),g.last_tally,g.odd_total h,
    startCorrection,if_neg (by omega),probes,rowCount,rowCount,insideSum,insideSum,
    show r.rowTerm a (r.wall 0 a) 0=0 by simp [rowTerm,bit]]
  unfold closing rowTerm bit
  split <;> simp only [if_pos,if_neg,Int.mul_one,Int.mul_zero] <;> omega

#print axioms Good.spin_endpoints
end Morgan.Bank.Road
