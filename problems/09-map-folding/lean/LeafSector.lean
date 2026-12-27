import LastVisit
import SealedSection

/-! Two leaves of the through forest localize the lower cut coordinates.
Inside their span every non-leaf negative step has a positive child in
the same span. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y m u v : Nat}

structure Tip (r : Road) (i : Nat) : Prop where
  within : i<r.len
  pulse : r.straight i
  none : ∀ j, j<r.len → ¬r.transit i j

theorem Tip.zero (t : r.Tip i) (k : Nat) (l : k≤r.len) : r.wind k i=0 := by
  have q (u : Nat) (v : u≤r.len) : total (r.signal i) u=0 :=
    no_contribution (fun _ b => t.none _ (by omega))
  simp [wind,crossing,q k l,q r.len (Nat.le_refl _)]

theorem Tip.ground (t : r.Tip i) (a : r.Active) :
    r.dir i=false ∧ r.level i=1 :=
  a.no_descendants t.within t.pulse t.none

def betweenTips (i j x : Nat) (d : Bool) : Int :=
  if d then 0 else if i<x ∧ x≤j then -1 else 0

theorem Tip.sector (s : r.Tip i) (t : r.Tip j) (u : i<j) (v : x≤r.len) (b : Bool) :
    r.pole x b i - r.pole x b j = betweenTips i j x (r.dir x == b) := by
  simp only [pole,lowerWind,s.zero x v,t.zero x v,betweenTips]
  cases r.dir x <;> cases b <;> simp <;> (repeat' split) <;> omega

theorem Door.sector (d : r.Door k m x y) (c : r.Core)
    (s : r.Tip i) (t : r.Tip j) (l : i<j) :
    betweenTips i j x (r.dir k) = betweenTips i j y (!r.dir m) := by
  have w := d.poles c s.within s.pulse
  have z := d.poles c t.within t.pulse
  have a := s.sector t l (d.start.bound d.upper) true
  have b := s.sector t l (d.foot.bound d.lower) false
  have p := c.good.child d.upper d.lower d.mark d.next.1.2
  rw [d.start.constant d.mark,show (r.dir k == true)=r.dir k by cases r.dir k <;> rfl] at a
  rw [d.foot.constant p,show (r.dir m == false)=(!r.dir m) by cases r.dir m <;> rfl] at b
  omega

theorem Core.inner_child (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (l : i<k) (u : k<j) (p : r.straight k) (f : r.dir k=false)
    (v : m<r.len) (a : r.Direct k m) : r.dir m=true ∧ i<m ∧ m<j := by
  have b := t.within
  have h (y : Nat) (w : limb m y) : r.dir m=true ∧ i<y ∧ y≤j := by
    obtain ⟨x,g,z⟩ := a.1.covered w
    have q : r.Door k m x y := ⟨by omega,v,p,a,g,w,z⟩
    have r1 := q.sector c s t (by omega)
    have b1 : i<x ∧ x≤j := by unfold limb at g;omega
    cases m1 : r.dir m <;> simp [betweenTips,f,b1,m1] at r1 ⊢
    split at r1 <;> first | assumption | omega
  have w := h _ (.inl rfl)
  have e := h _ (.inr rfl)
  exact ⟨w.1,w.2.1,e.2.2⟩

theorem Core.inner_positive (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (l : i<k) (u : k<j) (f : r.dir k=true)
    (v : m<r.len) (p : r.straight m) (a : r.Direct m k) :
    r.dir m=false ∧ i<m ∧ m<j := by
  have b := t.within
  have h (x : Nat) (w : limb m x) : r.dir m=false ∧ i<x ∧ x≤j := by
    obtain ⟨y,g,z⟩ := a.1.both w
    have q : r.Door m k x y := ⟨v,by omega,p,a,w,g,z⟩
    have r1 := q.sector c s t (by omega)
    have b1 : i<y ∧ y≤j := by unfold limb at g;omega
    cases m1 : r.dir m <;> simp [betweenTips,f,b1,m1] at r1 ⊢
    exact r1
  have w := h _ (.inl rfl)
  have e := h _ (.inr rfl)
  exact ⟨w.1,w.2.1,e.2.2⟩

theorem Core.sealed_between (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (h : ∀ k, i<k → k<j → r.straight k → r.dir k=false) : r.Sealed i j := by
  intro k l u p m v a
  by_cases e : k=i
  · subst k;exact (s.none _ v a).elim
  by_cases w : k=j
  · subst k;exact (t.none _ v a).elim
  obtain ⟨z,x,b,_⟩ := c.good.first_branch v a
  obtain ⟨g,y,d⟩ := c.inner_child s t (by omega) (by omega) p
    (h _ (by omega) (by omega) p) x b
  have := t.within
  exact Bool.noConfusion (g.symm.trans (h _ y d (c.good.child (by omega) x p b.1.2)))

#print axioms Core.inner_positive
#print axioms Core.sealed_between

end Morgan.Bank.Road
