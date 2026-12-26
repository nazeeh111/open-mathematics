import FanDoor
import GateZero

/-! Among families with no positive child, choose one whose earliest
contact comes last. Its nonzero side has no other positive family. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y u v : Nat}

def firstOf (r : Road) (i k : Nat) :=
  k<r.len ∧ r.inFan i k ∧ ∀ h, h<k → ¬r.inFan i h

structure Latest (r : Road) (i k : Nat) : Prop extends r.Fan i where
  start : r.firstOf i k
  latest : ∀ j m, r.Fan j → r.firstOf j m → m≤k

theorem Fan.first (f : r.Fan i) : ∃ k, r.firstOf i k := by
  suffices ∀ j, j<r.len → r.inFan i j → ∃ k, r.firstOf i k from
    this i f.within (.inl rfl)
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l p
    by_cases q : ∃ h, h<j ∧ r.inFan i h
    · obtain ⟨h,a,b⟩ := q
      exact ih h a (by omega) b
    exact ⟨j,l,p,fun h a b => q ⟨h,a,b⟩⟩

theorem Good.find_fan (g : r.Good) (l : i<r.len) (s : r.straight i) (p : r.dir i=true) :
    ∃ j, r.Fan j := by
  generalize e : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases q : ∃ j, j<r.len ∧ r.Direct i j ∧ r.dir j=true
    · obtain ⟨j,u,d,t⟩ := q
      exact ih (r.spanSize j) (by have := g.smaller_span u d.1;omega)
        u (g.child l u s d.1.2) t rfl
    refine ⟨i,l,s,p,?_⟩
    intro j u d
    cases t : r.dir j
    · rfl
    exact (q ⟨j,u,d,t⟩).elim

theorem Good.latest (g : r.Good) (l : i<r.len) (s : r.straight i) (p : r.dir i=true) :
    ∃ j k, r.Latest j k := by
  obtain ⟨a,v⟩ := g.find_fan l s p
  obtain ⟨m,t⟩ := v.first
  obtain ⟨k,_,⟨j,w,b⟩,h⟩ := last_before
    (fun k => ∃ j, r.Fan j ∧ r.firstOf j k) (n:=r.len) ⟨m,t.1,a,v,t⟩
  exact ⟨j,k,w,b,fun y z f x => h z x.1 ⟨y,f,x⟩⟩

theorem firstOf.quiet (d : r.firstOf i k) (l : x≤k) : r.flux i x=0 :=
  total_nil (fun h a => spoke_off (d.2.2 _ (by omega)))

theorem flux_step (r : Road) (i k : Nat) :
    r.flux i (k+1) = r.flux i k + r.spokes i k := total_step _ _

theorem firstOf.nonzero (d : r.firstOf i k) : r.flux i (k+1)≠0 := by
  rw [flux_step,d.quiet (Nat.le_refl _),spoke_on d.2.1,Int.zero_add]
  exact nonzero_weight r k

theorem Fan.arm (f : r.Fan i) (c : r.Core) (m : j<r.len)
    (d : r.inFan i j) (t : limb i x) : ∃ y, limb j y ∧ r.EqualWind x y := by
  rcases d with rfl|a
  · exact ⟨x,t,fun _ _ _ => rfl⟩
  obtain ⟨y,e,h⟩ := a.1.both t
  have w : r.Door i j x y := ⟨f.within,m,f.pulse,a,t,e,h⟩
  have b : r.dir x=true := (t.constant f.pulse).trans f.positive
  have g : r.dir y=false := (e.constant (c.good.child f.within m f.pulse a.1.2)).trans
    (f.branches _ m a)
  exact ⟨y,e,(w.roof c b g).symm⟩

theorem Fan.follows (f : r.Fan i) (c : r.Core) (w : r.firstOf i k)
    (p : r.Fan j) (l : r.flux j i≠0) (h : r.flux j (i+1)≠0) :
    r.flux j k≠0 := by
  rcases w.2.1 with e|d
  · rwa [← e]
  obtain ⟨x,t,e⟩ := d.1.covered (b:=k) (.inl rfl)
  have z : r.Door i k x k := ⟨f.within,w.1,f.pulse,d,t,.inl rfl,e⟩
  have a : r.dir x=true := (t.constant f.pulse).trans f.positive
  have u := p.door c z
  rw [if_pos a,if_pos (f.branches k w.1 d)] at u
  rw [← u]
  rcases t with rfl|rfl
  · exact l
  exact h

theorem Latest.boundary (f : r.Latest i k) (c : r.Core) (w : r.Fan j)
    (h : r.flux i j≠0) (v : r.flux i (j+1)≠0) : False := by
  obtain ⟨m,t⟩ := w.first
  exact w.follows c t f.toFan h v (f.start.quiet (f.latest j m w t))

theorem Latest.from_one (f : r.Latest i k) (c : r.Core) (l : j<r.len) (p : r.straight j)
    (u : r.dir j=true) (h : r.flux i j≠0) (v : r.flux i (j+1)≠0) : False := by
  apply f.boundary c _ h v
  refine ⟨l,p,u,?_⟩
  intro n m d
  cases a : r.dir n
  · rfl
  obtain ⟨y,b,e⟩ := d.1.both (a:=j) (.inl rfl)
  have z : r.Door j n j y := ⟨l,m,p,d,.inl rfl,b,e⟩
  have q := (b.constant (c.good.child l m p d.1.2)).trans a
  have t := f.toFan.door c z
  rw [if_pos u,if_neg (by simp [q])] at t
  exact (h t).elim

#print axioms Latest.from_one

end Morgan.Bank.Road
