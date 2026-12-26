import FanCharge

/-! A family with only negative children has zero projection on every lower value. The projected upper values can therefore be followed through a pair of aligned arms without constructing the whole graph. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y m : Nat}

def lowerWind (r : Road) (x j : Nat) : Int :=
  r.wind x j - if j<x then 1 else 0

def pole (r : Road) (x : Nat) (inside : Bool) (j : Nat) : Int :=
  if r.dir x = inside then r.wind x j else r.lowerWind x j

theorem restricted_sum (u : Nat → Int) (l : x≤n) :
    total (fun j => u j * if j<x then 1 else 0) n=total u x := by
  induction n with
  | zero =>
    have := Nat.eq_zero_of_le_zero l
    subst x;rfl
  | succ n ih =>
    by_cases h : x=n+1
    · subst x
      exact total_same (fun j m => by simp [m])
    rw [total_step,ih (by omega),if_neg (by omega : ¬n<x),Int.mul_zero,Int.add_zero]

theorem Fan.pole_sum (f : r.Fan i) (c : r.Core) (l : x≤r.len) (a : Bool) :
    total (fun j => r.spokes i j*r.pole x a j) r.len =
      if r.dir x=a then r.flux i x else 0 := by
  by_cases w : r.dir x=a
  · simp only [pole,if_pos w,f.project c l]
  simp only [pole,if_neg w,lowerWind,Int.mul_sub,total_difference,
    f.project c l,restricted_sum _ l,flux,Int.sub_self]

theorem pole_inside (r : Road) (x j : Nat) :
    r.pole x true j + r.innerTrace x j + r.base x = r.wind x j + r.traceAt x j := by
  simp only [pole,lowerWind,traceAt,innerTrace,outerTrace,shade,base,lid]
  by_cases b : x≤j
  · have z : ¬j<x := by omega
    cases h : r.dir x <;> simp [b,z,h] <;> omega
  have z : j<x := by omega
  cases h : r.dir x <;> simp [b,z,h] <;> omega

theorem pole_outside (r : Road) (y j : Nat) :
    r.pole y false j + r.outerTrace y j + r.lid y = r.wind y j + r.traceAt y j := by
  simp only [pole,lowerWind,traceAt,outerTrace,lid]
  by_cases b : y≤j
  · have z : ¬j<y := by omega
    cases h : r.dir y <;> simp [b,z,h] <;> omega
  have z : j<y := by omega
  cases h : r.dir y <;> simp [b,z,h] <;> omega

theorem Door.poles (t : r.Door k m x y) (c : r.Core)
    (l : j<r.len) (p : r.straight j) :
    2*(r.pole x true j-r.pole y false j)=r.indexAt x-r.indexAt y+
      2*total (r.fringe x y) (k%2)-2*r.base x+2*r.lid y := by
  have a1 := c.index_eq l p (t.start.bound t.upper)
  have a2 := c.index_eq l p (t.foot.bound t.lower)
  have d := t.equal c.good l p
  have t1 := pole_inside r x j
  have t2 := pole_outside r y j
  omega

theorem Fan.door (f : r.Fan i) (c : r.Core) (t : r.Door k m x y) :
    (if r.dir x=true then r.flux i x else 0) =
      if r.dir y=false then r.flux i y else 0 := by
  let Z := r.indexAt x-r.indexAt y+2*total (r.fringe x y) (k%2)-2*r.base x+2*r.lid y
  have h :
      total (fun j => (2:Int)*(r.spokes i j*(r.pole x true j-r.pole y false j))) r.len =
        total (fun j => Z*r.spokes i j) r.len := by
    apply total_same
    intro j l
    change 2*(r.spokes i j*(r.pole x true j-r.pole y false j)) = Z*r.spokes i j
    by_cases b : r.inFan i j
    · rw [← Int.mul_assoc,Int.mul_comm 2,Int.mul_assoc,
        t.poles c l (f.straight c.good l b),Int.mul_comm]
    simp [spoke_off b]
  simp only [Int.mul_sub,total_scale,total_difference,
    f.pole_sum c (t.start.bound t.upper),f.pole_sum c (t.foot.bound t.lower)] at h
  have z : total (r.spokes i) r.len=0 := f.zero c
  rw [z,Int.mul_zero] at h
  omega

theorem Fan.equal (f : r.Fan i) (c : r.Core) (l : x≤r.len) (h : y≤r.len)
    (e : r.EqualWind x y) : r.flux i x=r.flux i y := by
  rw [← f.project c l,← f.project c h]
  apply total_same
  intro j u
  change r.spokes i j*r.wind x j=r.spokes i j*r.wind y j
  by_cases w : r.inFan i j
  · rw [e j u (f.straight c.good u w)]
  simp [spoke_off w]

#print axioms Fan.door

end Morgan.Bank.Road
