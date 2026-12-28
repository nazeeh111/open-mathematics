import LimbTrace
import StillWind

namespace Morgan.Bank.Road
open Sweep

variable {r : Road} {i j a b k x y : Nat}

theorem total_fringe (r : Road) (a b n : Nat) :
    total (r.fringe a b) n = total (r.around b) n - total (r.around a) n -
      (if a<n then r.shade a else 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_step,ih,total_step,total_step,fringe]
    split <;> split <;> split <;> omega

def outerTrace (r : Road) (x i : Nat) := total (r.around x) (i+1)
def innerTrace (r : Road) (x i : Nat) :=
  r.outerTrace x i + if x≤i then r.shade x else 0

theorem Door.equal (d : r.Door i j a b) (g : r.Good) (l : k<r.len) (p : r.straight k) :
    r.outerTrace b k-r.innerTrace a k=total (r.fringe a b) (i%2) := by
  rw [← d.prefix_of_pulse g l p,total_fringe,innerTrace,outerTrace,outerTrace]
  split <;> split <;> omega

theorem outer_eq (t : r.dir x=false) (k : Nat) : r.traceAt x k=r.outerTrace x k := by
  simp [traceAt,outerTrace,lid,t]

theorem inner_eq (t : r.dir x=true) (k : Nat) : r.traceAt x k=r.innerTrace x k := by
  simp [traceAt,innerTrace,outerTrace,lid,shade,t]

theorem Door.roof (d : r.Door i j a b) (c : r.Core) (u : r.dir a=true)
    (v : r.dir b=false) : r.EqualWind b a := by
  apply c.trace_eq (d.foot.bound d.lower) (d.start.bound d.upper)
    (z:=total (r.fringe a b) (i%2))
  intro k l p
  rw [outer_eq v,inner_eq u,d.equal c.good l p]

theorem Door.shared (d : r.Door i j a b) (e : r.Door i x a y) (c : r.Core)
    (u : r.dir b=false) (v : r.dir y=false) : r.EqualWind b y := by
  apply c.trace_eq (d.foot.bound d.lower) (e.foot.bound e.lower)
    (z:=total (r.fringe a b) (i%2)-total (r.fringe a y) (i%2))
  intro k l p
  rw [outer_eq v,outer_eq u,← d.equal c.good l p,← e.equal c.good l p]
  omega

theorem Good.across_turn (g : r.Good) (l : k<r.len) (s : ¬r.straight k) :
    r.EqualWind k (k+1) := by
  intro i m p
  have h : ¬r.transit i k := fun w => s (g.child m l p w.2)
  have f : i≠k := by rintro rfl; contradiction
  rw [wind,wind,crossing,crossing,total_step,signal_off h,Int.add_zero]
  split <;> split <;> first | rfl | omega

theorem Core.on_edge (c : r.Core) (u : k ≤ r.len) (h : r.EqualWind k 0) :
    k=0 ∨ k=r.len := by
  by_cases b : k=0
  · exact .inl b
  right
  generalize d : r.len-k=n
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases v : k=r.len
    · exact v
    have l : k<r.len := by omega
    have s : ¬r.straight k := fun p => c.joined _ (by omega) l p (h.cut u)
    have f : k+1=r.len := ih (r.len-(k+1)) (by omega) l
      ((c.good.across_turn l s).symm.trans h) (by omega) rfl
    have z := c.ends.2
    rw [show r.len-1=k by omega] at z
    contradiction

end Morgan.Bank.Road
