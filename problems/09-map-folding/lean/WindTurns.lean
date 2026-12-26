import WindIndex

namespace Morgan.Bank.Road
open Sweep

variable {r : Road} {i j k : Nat}

theorem Active.back (a : r.Active) (g : r.Good) (e : r.grade=2) : r.rev.Active := by
  apply all_bars
  intro i l p
  have t := g.balance_rev l (k:=0) (Nat.zero_le _)
  rw [show total (r.signal i) 0=0 from rfl,Nat.sub_zero,Int.zero_add] at t
  have b := g.paint_back l p
  have f := grade_cut g l p
  change r.grade = r.level i + r.rev.level (r.bar i) at f
  have d := g.parts l
  have y := (weight_balance r i).mpr (a _ l p).2
  have m := (a _ l p).1
  rw [← d,Int.mul_add] at y
  constructor
  · rw [back_base l p,b];omega
  apply (weight_balance _ _).mp
  rw [len_rev,t,b,back_base l p]
  exact (weight_balance _ _).mpr (a _ l p).2

theorem Core.grade (c : r.Core) : r.grade=2 := by
  obtain ⟨l,u⟩ := c.ends
  have h : r.len-1<r.len := by omega
  have x := grade_cut c.good h u
  have b : (r.retreat 0).level (r.len-(r.len-1+1)) = r.base (r.len-1) := by
    rw [Nat.sub_add_cancel l,Nat.sub_self,level,letters]
    change r.base (r.len-0)+0=_
    have y : r.dir (r.len-1)=r.dir r.len := by
      unfold straight at u
      rwa [Nat.sub_add_cancel l] at u
    rw [Int.add_zero,Nat.sub_zero,base,base,y]
  have t := (weight_balance r _).mpr (c.active _ h u).2
  conv at t =>
    lhs;rhs;rhs;rhs;arg 2;rw [show r.len=r.len-1+1 by omega]
  rw [total_step,signal_off (no_self _ _),Int.add_zero] at t
  rw [x,b,(c.active _ h u).1]
  omega

theorem Good.opposite_wind (g : r.Good) (l : i<r.len) (p : r.straight i)
    (u : k≤r.len) : r.rev.wind (r.len-k) (r.bar i) = -r.wind k i := by
  have h := g.balance_rev l u
  have t := g.balance_rev l (k:=0) (Nat.zero_le _)
  rw [show total (r.signal i) 0=0 from rfl,Nat.sub_zero,Int.zero_add] at t
  have z : r.rev.crossing (r.bar i) (r.len-k) = -r.crossing i k := by
    unfold crossing
    rw [len_rev,t]
    have x : r.bar i=r.len-(i+1) := rfl
    split <;> split <;> omega
  rw [wind,z,g.paint_back l p,Int.mul_neg];rfl

theorem around_sum (r : Road) (u : k≤r.len) (b : j≤r.len+1) :
    total (r.rev.around (r.len-k)) j + total (r.around k) (r.len+1-j) =
      total (r.around k) (r.len+1) := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    have t := ih (by omega)
    rw [show r.len+1-j=r.len-j+1 by omega,total_step] at t
    have y : r.rev.around (r.len-k) j = r.around k (r.len-j) := by
      change r.around (r.len-(r.len-k)) (r.len-j) = _
      rw [Nat.sub_sub_self u]
    rw [total_step,y,show r.len+1-(j+1)=r.len-j by omega];omega

theorem Core.index_eq (c : r.Core) (l : i<r.len) (p : r.straight i) (u : k≤r.len) :
    2*(r.wind k i + r.traceAt k i) = r.indexAt k := by
  by_cases h : k≤i
  · exact c.good.forward_wind c.active l p h
  have x := c.good.rev.forward_wind (c.active.back c.good c.grade)
    (bar_bound l) (straight_back l p) (k:=r.len-k) (by unfold bar;omega)
  have y := c.good.level_back u
  have w := around_sum r u (show r.bar i+1≤r.len+1 by unfold bar; omega)
  have t := around_sum r u (show r.len-k≤r.len+1 by omega)
  rw [show r.len+1-(r.bar i+1)=i+1 by unfold bar;omega] at w
  rw [show r.len+1-(r.len-k)=k+1 by omega,total_step,
    off_shadow (show ¬r.contains k k by unfold contains;omega),Int.add_zero] at t
  have z : r.rev.dir (r.len-k) = r.dir k := by
    change r.dir (r.len-(r.len-k))=_
    rw [Nat.sub_sub_self u]
  rw [c.good.opposite_wind l p u,traceAt,indexAt,if_pos (show r.len-k≤r.bar i by unfold bar;omega),
    lid,base,z] at x
  rw [traceAt,indexAt,if_neg h,lid,base]
  rw [c.grade] at y
  cases d : r.dir k <;> simp only [d,if_true,Bool.false_eq_true,if_false] at x ⊢ <;> omega

end Morgan.Bank.Road
