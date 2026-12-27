import GateMiddle

/-! The exceptional case has two exposed negative ends of opposite charge. Its total charge is exactly that of one of them. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

structure Forked (r : Road) : Prop extends Core r where
  left : r.dir 0=false
  right : r.dir (r.len-1)=false

theorem Forked.fork (c : r.Forked) : r.Siblings 0 (r.len-1) :=
  c.negative_ends c.left c.right

theorem Forked.level_turn (c : r.Forked) : turn r.word=0 := by
  have q := c.grade
  have f : r.dir r.len=false := by
    rw [← Nat.sub_add_cancel c.ends.1]
    exact c.ends.2.symm.trans c.right
  simp only [grade,base,c.left,f,Bool.false_eq_true,if_false] at q
  omega

theorem Forked.opposed (c : r.Forked) : r.weight (r.len-1) = -r.weight 0 := by
  obtain ⟨k,l,h,t,p,q,m⟩ := c.fork
  let f := fun i => if i=0 then r.weight 0 else 0
  let g := fun i => if i=r.len-1 then r.weight (r.len-1) else 0
  have b := c.bound
  have w := c.good.collect_charge l h c.active (fun i => f i+g i) (by
    intro i u d
    rcases m i u d with rfl|rfl
    · simp [f,g,show 0≠r.len-1 by omega]
    simp [f,g,show r.len-1≠0 by omega]) (by
    intro i _ d
    have y : i≠0 := by rintro rfl; contradiction
    have z : i≠r.len-1 := by rintro rfl; contradiction
    simp [f,g,y,z])
  have x : total f r.len=r.weight 0 := by
    rw [total_one (f:=f) c.ends.1 (fun _ _ n => if_neg n)]; exact if_pos rfl
  have y : total g r.len=r.weight (r.len-1) := by
    rw [total_one (f:=g) (by omega : r.len-1<r.len) (fun _ _ n => if_neg n)]; exact if_pos rfl
  rw [total_plus,x,y,if_neg (by simp [t])] at w
  omega

theorem Forked.charge (c : r.Forked) :
    flow (r.dir 0) r.word = r.closing false := by
  have w := c.open_charge
  rwa [c.level_turn,Int.sub_zero] at w

theorem Forked.unit_sum (c : r.Forked) :
    flow (r.dir 0) r.word = 1 ∨ flow (r.dir 0) r.word = -1 := by
  rw [c.charge,closing]
  have e : r.chart.side 0=1 ∨ r.chart.side 0= -1 := by
    change (if r.dir 0=r.face 0 then (1:Int) else -1)=1 ∨
      (if r.dir 0=r.face 0 then (1:Int) else -1)= -1
    split <;> simp
  split <;> omega

theorem Forked.extreme (c : r.Forked) :
    flow (r.dir 0) r.word = r.weight 0 ∨ flow (r.dir 0) r.word = r.weight (r.len-1) := by
  rw [c.charge,c.opposed,closing,weight]
  (repeat' split) <;> omega

#print axioms Forked.extreme

end Morgan.Bank.Road
