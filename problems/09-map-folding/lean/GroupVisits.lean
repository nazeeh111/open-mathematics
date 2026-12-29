import GroupCoordinate

/-! All members of a group have the same two cut vectors, and its coordinate separates those vectors. Consequently the first and last crossings enclose a window with both cut equalities. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p h x y : Nat}

theorem Member.straight (v : r.Member p i) (c : r.Core) (s : r.Branch p)
    (l : i<r.len) : r.straight i := by
  rcases v with ⟨rfl,_⟩|v
  · exact s.pulse
  exact c.good.child s.within l s.pulse v.1.1.2

theorem Member.move (v : r.Member p i) (c : r.Core) (s : r.Branch p)
    (l : i<r.len) : r.groupCut p (i+1) ≠ r.groupCut p i := by
  have t := c.group_change s l
  rw [if_pos v] at t
  exact fun z => nonzero_weight r i (by omega)

theorem Member.arms (v : r.Member p i) (w : r.Member p j) (c : r.Core)
    (s : r.Branch p) (l : i<r.len) (m : j<r.len) (a : limb i x) :
    ∃ y, limb j y ∧ r.EqualWind x y := by
  rcases v with ⟨rfl,z⟩|v
  · rcases w with ⟨rfl,_⟩|w
    · exact ⟨x,a,fun _ _ _ => rfl⟩
    obtain ⟨y,b,h⟩ := w.1.1.both a
    have d : r.Door p j x y := ⟨s.within,m,s.pulse,w.1,a,b,h⟩
    exact ⟨_,b,(d.roof c ((a.constant s.pulse).trans z)
      (w.negative c.good s.within s.pulse m b)).symm⟩
  obtain ⟨u,b,h⟩ := v.1.1.covered a
  have d : r.Door p i u x := ⟨s.within,l,s.pulse,v.1,b,a,h⟩
  have f := v.negative c.good s.within s.pulse l a
  rcases w with ⟨rfl,z⟩|w
  · exact ⟨_,b,d.roof c ((b.constant s.pulse).trans z) f⟩
  obtain ⟨y,g,e⟩ := w.1.1.both b
  have t : r.Door p j u y := ⟨s.within,m,s.pulse,w.1,b,g,e⟩
  exact ⟨_,g,d.shared t c f (w.negative c.good s.within s.pulse m g)⟩

theorem Branch.fixed_group (s : r.Branch p) (c : r.Core) (l : x≤y) (u : y≤r.len)
    (off : ∀ k, x≤k → k<y → ¬r.Member p k) :
    r.groupCut p x = r.groupCut p y := by
  induction y with
  | zero => rw [Nat.eq_zero_of_le_zero l]
  | succ y ih =>
    by_cases z : x=y+1
    · rw [z]
    have e := c.group_change s u
    rw [if_neg (off y (by omega) (by omega))] at e
    exact (ih (by omega) (by omega) (fun k a b => off k a (by omega))).trans (by omega)

structure GroupRange (r : Road) (p i j : Nat) : Prop where
  step : r.Branch p
  bound : j<r.len
  first : r.Member p i
  last : r.Member p j
  early : ∀ k, k<i → ¬r.Member p k
  late : ∀ k, j<k → k<r.len → ¬r.Member p k

theorem Member.range (v : r.Member p k) (s : r.Branch p) (l : k<r.len) :
    ∃ i j, r.GroupRange p i j ∧ i≤k ∧ k≤j := by
  obtain ⟨i,a,b⟩ := pick_first (r.Member p) ⟨_,v⟩
  obtain ⟨j,q,d,t⟩ := last_before (r.Member p) (n:=r.len) ⟨k,l,v⟩
  exact ⟨_,_,⟨s,q,a,d,b,fun h f g e => Nat.not_le_of_gt f (t h g e)⟩,
    Nat.le_of_not_gt (fun z => b k z v),t k l v⟩

theorem GroupRange.order (e : r.GroupRange p i j) : i≤j :=
  Nat.le_of_not_gt (fun l => e.early j l e.last)

theorem GroupRange.outside (e : r.GroupRange p i j) (c : r.Core) :
    r.groupCut p i = r.groupCut p (j+1) := by
  have := e.order
  have b := e.bound
  have u : r.EqualWind 0 r.len := fun _ l _ => (wind_zero _ _).trans (wind_end l).symm
  exact (e.step.fixed_group c (Nat.zero_le i) (by omega)
    (fun _ _ t => e.early _ t)).symm.trans
    ((u.group c e.step).trans (e.step.fixed_group c (show j+1≤r.len from b)
      (Nat.le_refl _) (fun _ a t => e.late _ a t)).symm)

theorem GroupRange.cuts (e : r.GroupRange p i j) (c : r.Core) :
    r.EqualWind i (j+1) ∧ r.EqualWind (i+1) j := by
  have := e.order
  have m := e.bound
  have l : i<r.len := by omega
  have z := e.outside c
  obtain ⟨x,w,f⟩ := e.first.arms e.last c e.step l m (x:=i) (.inl rfl)
  obtain ⟨y,g,t⟩ := e.first.arms e.last c e.step l m (x:=i+1) (.inr rfl)
  rcases w with rfl|rfl
  · exact (e.last.move c e.step m (z.symm.trans (f.group c e.step))).elim
  rcases g with rfl|rfl
  · exact ⟨f,t⟩
  exact (e.first.move c e.step l ((t.group c e.step).trans z.symm)).elim

theorem GroupRange.window (e : r.GroupRange p i j) (c : r.Core) :
    r.TwoCuts i j := by
  have := e.order
  have m := e.bound
  have l : i<r.len := by omega
  obtain ⟨a,b⟩ := e.cuts c
  have u : i<j := by
    apply Nat.lt_of_le_of_ne e.order
    rintro rfl
    exact e.first.move c e.step l (a.group c e.step).symm
  exact ⟨⟨e.order,m,e.first.straight c e.step l,e.last.straight c e.step m,
    fun k _ h => a _ (by omega)⟩,u,fun k _ h => b _ (by omega)⟩

theorem GroupRange.opposite (e : r.GroupRange p i j) (c : r.Core) :
    r.weight i = -r.weight j := by
  have m := e.bound
  have := e.order
  have a := c.group_change e.step (show i<r.len by omega)
  have b := c.group_change e.step m
  rw [if_pos e.first] at a
  rw [if_pos e.last] at b
  have t := e.outside c
  have h := (e.cuts c).2.group c e.step
  omega

#print axioms GroupRange.window
#print axioms GroupRange.opposite
end Morgan.Bank.Road
