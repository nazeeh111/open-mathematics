import WindowPeel
import TwoRuns

/-! When deleting the first and last straight steps, only the two
boundary runs disappear. If a formerly nonzero upper value becomes
zero, the common boundary value in the smaller interval is zero
as well. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y l m z : Nat}

theorem constant_of_runs (b : j<r.len) (s : r.straight i)
    (h : ∀ l m, i≤l → m≤j → r.successive l m → r.runValue l m k=0) :
    r.ConstantAt i j k := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro p q t
    by_cases e : i=x
    · rw [e]
    obtain ⟨y,d,f,g⟩ := last_before r.straight (n:=x) ⟨i,by omega,s⟩
    have a := g i (by omega) s
    have v : r.InRun (y+1) x := by
      intro u _ w
      exact ⟨fun l => Nat.le_of_not_gt (fun z => by have := g _ z w;omega),
        fun l => by omega⟩
    have z := h _ _ a q ⟨d,by omega,f,t,v⟩
    rw [runValue] at z
    have := ih y d a (by omega) f
    omega

theorem Raised.trimming (w : r.Raised i j) (c : r.Core)
    (u : r.successive i x) (v : r.successive y j) (f : x≤y)
    (e : r.EqualOn i j (i+1) j)
    (d : x<k) (t : k≤y) (z : r.ConstantAt x y k) :
    r.ConstantAt x y x := by
  have a := u.1
  have b := v.1
  have q := w.bound
  have no := w.clear k (by omega) (by omega)
  have edge : r.runValue i x k≠0 ∨ r.runValue y j k≠0 := by
    by_cases g : r.runValue i x k=0
    · right
      intro h
      rw [runValue] at g h
      apply no
      intro l l1 l2 s
      by_cases l3 : l=i
      · rw [l3]
      by_cases l4 : l=j
      · rw [l4]
        have := z y f (Nat.le_refl _) v.2.2.1
        omega
      have lx := (u.2.2.2.2 l (by omega) s).mp (by omega)
      have ly := v.2.2.2.2 l (by omega) s
      have := z l lx (by omega) s
      omega
    exact .inl g
  apply constant_of_runs (by omega) u.2.2.2.1
  intro l m g h p
  have p1 := p.1
  have p2 := p.2.1
  have p3 := p.2.2.1
  have p4 := p.2.2.2.1
  have y0 : r.runValue l m k=0 := by
    rw [runValue,z l g (by omega) p3,z m (by omega) h p4,Int.sub_self]
  have ef := u.2.2.2.2.move_wind c.good (by omega) (by omega)
  have eg := v.2.2.2.2.move_wind c.good (by omega) (by omega)
  have c0 : r.runValue l m (i+1)=0 := by
    rcases edge with r1|r2
    · exact c.two_runs u p (.inl g) (by omega) (by omega) r1 y0
    have b1 := c.two_runs v p (.inr h) (by omega) (by omega) r2 y0
    rw [runValue,eg l (by omega) p3,eg m p2 p4] at b1
    rw [runValue,e l (by omega) (by omega) p3,e m (by omega) (by omega) p4]
    exact b1
  rw [runValue,ef l (by omega) p3,ef m p2 p4] at c0
  exact c0

theorem Raised.interior_test (w : r.Raised i j) (c : r.Core)
    (e : r.EqualOn i j (i+1) j) : r.WindowTest (i+1) j := by
  by_cases s : ∃ x, i<x ∧ x<j ∧ r.straight x
  · obtain ⟨k,l,b,t⟩ := s
    have q := w.bound
    obtain ⟨x,d,f,g,z⟩ := following r (by omega : i+1<r.len) c.ends.2
    obtain ⟨y,a,h,p⟩ := previous r (by omega : 0<j) c.first
    have u1 := (z k (by omega) t).mp l
    have u2 := p k (by omega) t
    have w1 : r.successive i x := ⟨d,f,w.first,g,z⟩
    have w2 : r.successive y j := ⟨a,q,h,w.last,p⟩
    have step : r.Window x y := by
      refine ⟨by omega,by omega,g,h,?_⟩
      intro n m r1 t1
      have v := z.move_wind c.good (by omega) (by omega)
      have v' := p.move_wind c.good (by omega) (by omega)
      rw [← v n (by omega) t1,v' n (by omega) t1]
      exact e n (by omega) (by omega) t1
    refine .inr ⟨x,y,d,a,z,p,step,?_⟩
    by_cases a1 : r.ConstantAt x y x
    · exact .inl a1
    exact .inr ⟨step,fun _ d t b => a1 (w.trimming c w1 w2 step.order e d t b)⟩
  exact .inl (fun k l t p => s ⟨k,l,t,p⟩)

#print axioms Raised.interior_test
end Morgan.Bank.Road
