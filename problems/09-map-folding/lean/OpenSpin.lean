import GateRows

/-! A turning formula for an open wall trajectory with an unmatched end at either side. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def startCorrection (r : Road) (a : Bool) (i : Nat) :=
  total (r.rowTerm a (r.wall 0 a)) i +
    if i%2=0 then r.rowTerm a (r.wall 0 a) i else 0

theorem Good.correct_step (g : r.Good) (l : i<r.len) (a : Bool) :
    r.startCorrection a (i+1) = r.startCorrection a i +
      (if i%2=0 then 0 else r.past a (i+1) 0-r.past a i 0) := by
  rw [startCorrection,startCorrection,total_step]
  by_cases q : i%2=0
  · rw [if_pos q,if_neg (by omega : ¬(i+1)%2=0),if_pos q]
  have y := g.legal.color (i:=i) (show i<r.chart.s.n from Nat.lt_succ_of_le (Nat.le_of_lt l))
  rw [if_neg q] at y
  rw [if_neg q,if_neg q,if_pos (by omega : (i+1)%2=0),past,past,rowTerm,rowTerm,
    g.side_drop l,y,Int.neg_neg,Int.neg_mul]
  omega

theorem Good.spin_pair (g : r.Good) (l : i < r.len)
    (u : k+1<i) (p : k%2=i%2) (a : Bool) :
    r.past a (i+1) k + r.past a (i+1) (k+1) = r.past a i k + r.past a i (k+1) := by
  have t := g.along (a:=a) (b:=a) l (show k<r.len by omega) p.symm (.inl (by omega))
  have q := parallel t (g.ne (by omega) (by omega) (.inl (by omega)))
    (g.ne (by omega) (by omega) (.inl (by omega))) (g.ne l (by omega) (.inl (by omega)))
    (g.ne l (by omega) (.inl (by omega)))
  unfold past
  rw [g.side_drop (show k<r.len by omega),Int.neg_mul,Int.neg_mul,
    ← Int.sub_eq_add_neg,← Int.sub_eq_add_neg,← Int.mul_sub,← Int.mul_sub]
  congr 1
  omega

theorem Good.spin_sum (g : r.Good) (l : k≤r.len) (a : Bool) :
    total (r.spin a) k = total r.chart.side k - 2*r.tally a k + 2*r.startCorrection a k := by
  induction k with
  | zero => simp [total,tally,startCorrection,rowTerm,bit]
  | succ k ih =>
    have w : r.tally a (k+1) = r.tally a k +
        (if k%2=0 then 0 else r.past a (k+1) 0-r.past a k 0) + r.past a (k+1) k := by
      rw [tally,tally,total_step]
      exact congrArg (· + _) (balance_tip (fun _ t p => g.spin_pair l t p a))
    have h := g.ne (i:=k) (j:=k+1) (a:=a) (b:=a) (by omega) l (.inl (by omega))
    have e : r.spin a k = r.chart.side k - 2*r.past a (k+1) k := by
      unfold spin past bit
      split <;> split <;> simp only [Int.mul_zero,Int.mul_one] <;> omega
    rw [total_step,total_step,ih (by omega),g.correct_step l,w,e]
    omega

theorem Core.side_total (c : r.Core) :
    total r.chart.side r.len=r.chart.side 0 := by
  have t := balance_tip (f:=r.chart.side) (g:=fun _ => 0) (n:=r.len)
    (by
      intro k h _
      rw [c.good.side_drop (show k<r.len by omega)]
      simp only [Int.add_zero];omega)
  rw [t,if_neg (by have := c.odd;omega),
    total_nil (f:=fun _ => 0) (fun _ _ => rfl),Int.sub_zero,Int.zero_add]

theorem Good.last_tally (g : r.Good) (a : Bool) :
    r.tally a r.len = total r.chart.side r.len - total (r.rowTerm a (r.wall r.len a)) r.len := by
  rw [tally,← total_difference]
  apply total_same
  intro i l
  have n := g.ne (i:=i) (j:=r.len) (a:=a) (b:=a) (by omega) (by omega) (.inl (by omega))
  unfold past rowTerm bit
  split <;> split <;> simp only [Int.mul_one,Int.mul_zero] <;> omega

theorem first_spin (r : Road) (i : Nat) :
    r.spin false i = unit (r.dir i) (r.read i (i+1)) - riseOf (r.read i (i+1)) := by
  change (if r.wall i false < r.wall (i+1) false then
    (if r.dir i=r.face i then (1:Int) else -1) else -(if r.dir i=r.face i then (1:Int) else -1)) = _
  cases h : r.dir i <;> cases f : r.face i <;> cases t : r.dir (i+1) <;>
    by_cases y : r.wall i false < r.wall (i+1) false <;> simp [read,h,f,t,y] <;> decide

theorem first_total (r : Road) (i : Nat) :
    total (r.spin false) i = flow (r.dir 0) (r.letters 0 i) - turn (r.letters 0 i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total_step,ih,first_spin,letters_split r 0 i 1,flow_app,letters_run,turn_app,
      Nat.zero_add,letters,letters,turn_cons,flow,flow,show turn []=0 from rfl]
    omega

end Morgan.Bank.Road
