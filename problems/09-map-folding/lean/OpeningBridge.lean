import TwinSplit
import Circulate
import WordWrite

/-! Reduce completeness on arbitrary bit strings to open physical
paths from the exterior to an innermost positive visit. -/
namespace Morgan.Bank
open Comb DiskWords

def OpenPaths := ∀ r : Road, r.Good → r.root 0 → r.leaf r.len →
  r.dir r.len=true → r.Opening

theorem Rooted.from_paths {v : Strip} (a : Rooted v) (op : OpenPaths) : Arm (segment v) := by
  have p : a.road.dir 0=false := a.neg
  obtain ⟨k,lk,hk,lf,pos⟩ := a.good.tip_exists p
  obtain ⟨outer,other⟩ := a.good.both a.roadRoot p
  let r := a.road.doubled
  have top : r.len = a.road.last := rfl
  have g : r.Good := a.good.double
  have fr : (r.front k).root 0 := fun i h => outer i (Nat.le_trans h hk)
  have br : (r.retreat k).root 0 := by
    intro i l
    change i ≤ r.len-k at l
    change ¬r.contains (r.len-i) (r.len-0)
    rw [Nat.sub_zero]
    exact other _ (by omega) (by omega)
  have fl : (r.front k).leaf (r.front k).len := fun i h => lf i (Nat.le_trans h hk)
  have bl : (r.retreat k).leaf (r.retreat k).len := by
    intro i _
    change ¬r.contains (r.len-(r.len-k)) (r.len-i)
    rw [Nat.sub_sub_self (show k ≤ r.len from hk)]
    exact lf _ (Nat.sub_le _ _)
  have bd : (r.retreat k).dir (r.retreat k).len=true := by
    change r.dir (r.len-(r.len-k)) = _
    rwa [Nat.sub_sub_self (show k≤r.len from hk)]
  have m := op (r.front k) (g.front hk) fr fl pos
  have n := op (r.retreat k) (g.retreat hk) br bl bd
  have j : (r.front k).dir 0 = false := by
    change a.road.doubled.dir 0 = _
    simp [Road.doubled,p]
  have h : (r.retreat k).dir 0 = true := by
    change a.road.doubled.dir (a.road.last-0) = _
    simp [Road.doubled,show ¬a.road.last ≤ a.road.len by unfold Road.last; omega,p]
  rw [Road.Opening,if_neg (by rw [j]; decide)] at m
  rw [Road.Opening,if_pos h] at n
  rw [Arm,← a.doubled_word,g.split hk]
  exact m.join n.rev

end Morgan.Bank

namespace Morgan.Packed
open Bank ThreeRows.Rectangles ThreeRows.Bounded.Bits

theorem from_paths (op : OpenPaths) (w : Word) (h : atHeight 2 w) : Boundary.marked w := by
  obtain ⟨n,l,f⟩ := (at_two w).mp h
  have ok := local_checks (w:=w) l f
  have a := agreement (w:=w) n l ok
  apply recognize l ok
  obtain ⟨r,t⟩ := f
  obtain ⟨k,b,⟨p⟩,⟨q⟩⟩ := Bank.splitAt a t
  exact together b (p.from_paths op) (q.from_paths op)

end Morgan.Packed
