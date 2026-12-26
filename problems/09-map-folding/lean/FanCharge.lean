import PortRise
import GateRows

/-! Isolate a family consisting of one positive straight step and all its
immediate children, when every such child is negative. Its prefix charge
is a linear combination of the cut coordinates. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


structure Fan (r : Road) (i : Nat) : Prop where
  within : i<r.len
  pulse : r.straight i
  positive : r.dir i=true
  branches : ∀ j, j<r.len → r.Direct i j → r.dir j=false

def inFan (r : Road) (i j : Nat) := i=j ∨ r.Direct i j

open Classical in
noncomputable def spokes (r : Road) (i j : Nat) : Int :=
  if r.inFan i j then r.weight j else 0

noncomputable def flux (r : Road) (i k : Nat) := total (r.spokes i) k

theorem spoke_on (h : r.inFan i j) : r.spokes i j = r.weight j := if_pos h
theorem spoke_off (h : ¬r.inFan i j) : r.spokes i j = 0 := if_neg h

theorem Fan.straight (f : r.Fan i) (g : r.Good) (m : j<r.len) (h : r.inFan i j) :
    r.straight j := by
  rcases h with rfl|q
  · exact f.pulse
  exact g.child f.within m f.pulse q.1.2

theorem Fan.zero (f : r.Fan i) (c : r.Core) : r.flux i r.len=0 := by
  classical
  let a := fun k => if k=i then r.weight i else 0
  have y := c.good.collect_charge f.within f.pulse c.active
    (fun k => r.spokes i k - a k) (by
      intro k _ q
      change r.spokes i k-a k=_
      rw [spoke_on (.inr q.1)]
      simp [a,Ne.symm q.1.1.diff]) (by
      intro k l p
      by_cases h : k=i
      · subst k; simp [a,spoke_on (i:=i) (r:=r) (.inl rfl)]
      have b : ¬r.inFan i k := fun d => p ⟨d.resolve_left (Ne.symm h),
        f.branches _ l (d.resolve_left (Ne.symm h))⟩
      simp [a,h,spoke_off b])
  rw [total_difference,total_one (f:=a) f.within (fun _ _ e => if_neg e),
    show a i=r.weight i from if_pos rfl,if_pos f.positive] at y
  unfold flux
  omega

theorem unit_paint (r : Road) (i : Nat) : r.paint i * r.paint i=1 := by
  unfold paint orientWall
  (repeat' split) <;> decide

theorem Active.weighted_change (a : r.Active) (m : j<r.len) (p : r.straight j)
    (k : Nat) :
    r.weight j * (r.wind (k+1) j-r.wind k j) =
    if r.dir j then r.subtree j k else -r.signal j k := by
  have v : r.crossing j (k+1) - r.crossing j k =
      r.signal j k + if j=k then (if r.dir j then r.weight j else 0) else 0 := by
    rw [crossing,crossing,total_step,(a _ m p).2]
    (repeat' split) <;> omega
  rw [wind,wind,← Int.mul_sub,v,← Int.mul_assoc,subtree]
  by_cases h : j=k
  · subst k
    rw [signal_off (no_self r j),if_pos rfl,if_pos rfl,Int.zero_add]
    cases t : r.dir j <;> simp [t,weight_eq,unit_paint]
  rw [if_neg h,if_neg h,Int.add_zero]
  cases t : r.dir j <;> simp [t,weight_eq,Int.neg_mul,unit_paint]

theorem Fan.increment (f : r.Fan i) (c : r.Core) (v : k<r.len) :
    total (fun j => r.spokes i j * (r.wind (k+1) j-r.wind k j)) r.len =
    r.spokes i k := by
  classical
  let ar := fun j => if j=i then r.subtree i k else 0
  let br := fun j => if r.Direct i j then r.signal j k else 0
  have h : total ar r.len=r.subtree i k := by
    rw [total_one f.within (fun _ _ d => if_neg d)]
    exact if_pos rfl
  have e : total (fun j => r.spokes i j * (r.wind (k+1) j-r.wind k j)) r.len =
      total (fun j => ar j-br j) r.len := by
    apply total_same
    intro j m
    by_cases w : r.inFan i j
    · rw [spoke_on w,c.active.weighted_change m (f.straight c.good m w)]
      rcases w with rfl|t
      · have z : ¬r.Direct i i := fun a => no_self _ _ a.1
        simp [ar,br,z,f.positive]
      simp [ar,br,Ne.symm t.1.diff,t,f.branches j m t]
    have y : j≠i := fun q => w (.inl q.symm)
    have z : ¬r.Direct i j := fun q => w (.inr q)
    simp [spoke_off w,ar,br,y,z]
  rw [e,total_difference,h]
  by_cases w : r.transit i k
  · obtain ⟨j,m,d,t⟩ := c.good.first_branch v w
    have h1 : total br r.len=br j := by
      apply total_one m
      intro z l b
      by_cases z1 : r.Direct i z
      · have b1 : ¬r.transit z k := fun z2 => b (c.good.branch_unique f.within f.pulse
          v l m z1 d (.inr z2) t)
        simp [br,z1,signal_off b1]
      exact if_neg z1
    rw [h1,subtree_on (.inr w),show br j = r.signal j k from if_pos d]
    rcases t with rfl|q
    · rw [signal_off (no_self _ _),Int.sub_zero,spoke_on (.inr d)]
    have y : ¬r.inFan i k := fun a => (a.resolve_left w.diff).2 _ m d.1 q
    rw [signal_on q,Int.sub_self,spoke_off y]
  have t : total br r.len=0 := by
    apply total_nil
    intro j _
    by_cases z : r.Direct i j
    · rw [show br j = r.signal j k from if_pos z,
        signal_off (show ¬r.transit j k from fun a => w (z.1.trans a))]
    exact if_neg z
  rw [t,Int.sub_zero]
  by_cases d : i=k
  · rw [spoke_on (.inl d),subtree_on (.inl d)]
  rw [subtree_off (fun a => w (a.resolve_left d)),
    spoke_off (fun a => w (a.resolve_left d).1)]

theorem Fan.project (f : r.Fan i) (c : r.Core) (l : k≤r.len) :
    total (fun j => r.spokes i j*r.wind k j) r.len = r.flux i k := by
  induction k with
  | zero =>
    rw [total_nil (by intro j _;rw [wind_zero,Int.mul_zero])]
    rfl
  | succ k ih =>
    have t := f.increment c l
    simp only [Int.mul_sub,total_difference,ih (by omega)] at t
    rw [flux,total_step]
    unfold flux at t
    omega

#print axioms Fan.project

end Morgan.Bank.Road
