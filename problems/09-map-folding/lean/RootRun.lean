import CommonRun
import WindowContour

/-! Find the first available run on the rank path to any interior column. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l m x : Nat}

/-- At a wall belonging to this run, the two neighboring counts
are the upper value and that value minus one. -/
theorem Core.run_sides (c : r.Core) (s : r.successive i j)
    (l : i<k) (u : k≤j) (d : r.Beside z k a) :
    r.runCount i j z=r.runValue i j (i+1) ∨
    r.runCount i j z=r.runValue i j (i+1)-1 := by
  have q := s.2.1
  have v := Nat.lt_of_le_of_lt u q
  have m := Nat.lt_trans l v
  have h := c.index_eq m s.2.2.1 (Nat.le_of_lt v)
  have t := c.index_eq q s.2.2.2.1 (Nat.le_of_lt v)
  have w := (s.within l u).move_wind c.good (by omega) (by omega)
  rw [runValue,w i m s.2.2.1,w j q s.2.2.2.1]
  rw [runCount,d.prefix c.good (by omega) v q,d.prefix c.good (by omega) v m,
    if_pos u,if_neg (by omega : ¬k≤i),insideSum,insideSum]
  rw [traceAt,if_neg (by omega : ¬k≤i)] at h
  rw [traceAt,if_pos u] at t
  have := cover_sides r k z
  have := lid_base r k
  omega

theorem Core.run_range (c : r.Core) (s : r.successive i j)
    (b : 0<x) (d : x<r.len) (h : r.runValue i j x≠0) :
    r.runValue i j x=r.runValue i j (i+1) ∨
    r.runValue i j x=r.runValue i j (i+1)-1 := by
  obtain ⟨z,a,t,q⟩ := c.good.upper_gap d
  have e := c.upper_count s b d t (.inl q)
  rw [← e] at h ⊢
  clear e t q
  induction z with
  | zero => exact False.elim (h (runCount_zero _ _ _))
  | succ z ih =>
    by_cases v : r.runCount i j z = r.runCount i j (z+1)
    · rw [← v] at h ⊢
      exact ih h
    obtain ⟨k,l,u,a,w⟩ := runCount_change r s.1 v
    rw [← w]
    exact c.run_sides s l u (c.good.after_wall (by have := s.2.1;omega) a)

theorem successive.apart (s : r.successive i j) (t : r.successive l m) :
    i=l ∧ j=m ∨ j≤l ∨ m≤i := by
  have a := s.1
  have b := t.1
  have u := s.2.1
  have v := t.2.1
  have e := s.2.2.2.2 l (by omega) t.2.2.1
  have f := t.2.2.2.2 i (by omega) s.2.2.1
  have h := s.2.2.2.2 m v t.2.2.2.1
  have q := t.2.2.2.2 j u s.2.2.2.1
  omega

/-- A run whose lower value is zero. -/
structure RootRun (r : Road) (i j : Nat) : Prop where
  next : r.successive i j
  one : r.runValue i j (i+1)=1
  rest : ∀ l m, r.successive l m → j≤l ∨ m≤i → r.runValue l m (i+1)=0

theorem RootRun.hit (g : r.RootRun i j) (c : r.Core)
    (b : 0<x) (d : x<r.len) (h : r.runValue i j x≠0) :
    r.runValue i j x=1 := by
  have := g.one
  have := c.run_range g.next b d h
  omega

theorem Core.has_value (c : r.Core) (b : 0<x) (d : x<r.len) :
    ∃ i j, r.successive i j ∧ r.runValue i j x≠0 := by
  apply Classical.byContradiction
  intro no
  have t := c.bound
  have z : r.ConstantAt 0 (r.len-1) x :=
    constant_of_runs (by omega) c.first
      (fun l m _ _ s => Classical.byContradiction (fun a => no ⟨l,m,s,a⟩))
  obtain ⟨j,v,p,h⟩ := c.good.still c.ends.1 c.first
  have y := h x (Nat.le_of_lt d)
  have w := z j (by omega) (by omega) p
  have a := c.on_edge (Nat.le_of_lt d) (by
    intro i u s
    rw [z i (by omega) (by omega) s,← w,y,wind_zero])
  omega

/-- Follow rank thresholds up to the first change in a
coordinate contributing to the chosen column. Distinct runs
pin one another's counts at a change. -/
theorem Core.root_hit (c : r.Core) (b : 0<x) (d : x<r.len) :
    ∃ i j, r.RootRun i j ∧ r.runValue i j x=1 := by
  let F := fun z => ∃ l m, r.successive l m ∧
    r.runValue l m x≠0 ∧ r.runCount l m z≠0
  have e : ∃ n, F n := by
    obtain ⟨i,j,s,h⟩ := c.has_value b d
    obtain ⟨z,a,t,q⟩ := c.good.upper_gap d
    exact ⟨z,i,j,s,h,fun v => h ((c.upper_count s b d t (.inl q)).symm.trans v)⟩
  obtain ⟨n,⟨i,j,s,h,k⟩,u⟩ := pick_first F e
  cases n with
  | zero => exact (k (runCount_zero _ _ _)).elim
  | succ n =>
    have g : r.runCount i j n ≠ r.runCount i j (n+1) := by
      intro eq
      exact u n (by omega) ⟨i,j,s,h,fun y => k (eq.symm.trans y)⟩
    have f (l m) (v : r.successive l m) (o : j≤l ∨ m≤i) :
        r.runValue l m (i+1)=0 := by
      by_cases t : r.runValue l m x=0
      · exact c.two_runs s v o b d h t
      have y := (c.fixed_other s v o n g).1
      exact Classical.byContradiction (fun r1 =>
        u n (by omega) ⟨l,m,v,t,fun w => r1 (y.symm.trans w)⟩)
    have m := s.1
    have l := s.2.1
    obtain ⟨p,q,y,w⟩ := c.has_value (by omega : 0<i+1) (by omega)
    have z : r.runValue i j (i+1)≠0 := by
      rcases s.apart y with ⟨rfl,rfl⟩|o
      · exact w
      exact (w (f p q y o)).elim
    have g0 : r.runCount i j n=0 :=
      Classical.byContradiction (fun v => u n (by omega) ⟨i,j,s,h,v⟩)
    obtain ⟨y,l1,l2,a,w1⟩ := runCount_change r m g
    have w2 : r.Beside n y a := w1 ▸ Beside.at_wall _ _ _
    have := c.run_sides s l1 l2 w2
    have r1 : r.RootRun i j := ⟨s,by omega,f⟩
    exact ⟨i,j,r1,r1.hit c b d h⟩

#print axioms Core.root_hit
end Morgan.Bank.Road
