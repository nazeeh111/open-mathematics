import LocalShift

/-! A coordinate at the end of an aligned descent can differ from
its initial value only if some link straddles that exact step.
This tests a single step even when a visit contains many links. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q x y h m : Nat}

def Straddled (r : Road) (e p m i j h : Nat) :=
  ∃ q k x y, r.HitPair e p i j q k ∧ r.Door q k x y ∧
    r.contains y m ∧ Cuts h x y ∧ r.wind x h≠r.wind y h

theorem Core.trace_link (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (u : r.OuterBranch e) (w : p<r.len) (a : p<i ∨ j<p)
    (h1 : ¬r.Tip p) (b : r.touch e p) (g : limb e x) :
    ∃ m, limb p m ∧ r.slot e x p m ∧
      ∀ h, i<h → h<j → r.straight h → r.wind x h≠r.wind m h →
        r.Straddled e p m i j h := by
  suffices ∀ q x, q<r.len → r.straight q → r.touch e q → r.touch q p → limb q x →
    ∃ m, limb p m ∧ r.slot q x p m ∧
      ∀ h, i<h → h<j → r.straight h → r.wind x h≠r.wind m h →
        r.Straddled e p m i j h from
      this e x u.within u.pulse (.inl rfl) b g
  intro q x l f y z d
  generalize v : r.spanSize q=n
  induction n using Nat.strongRecOn generalizing q x with
  | ind n ih =>
    rcases z with rfl|z
    · exact ⟨_,d,.inl ⟨rfl,rfl⟩,fun _ _ _ _ n => (n rfl).elim⟩
    obtain ⟨k,l1,g1,g2⟩ := c.good.first_branch w z
    obtain ⟨v1,s1,b1⟩ := g1.1.both d
    have d1 : r.Door q k x v1 := ⟨l,l1,f,g1,d,s1,b1⟩
    have nk : ¬r.Tip k := by
      rcases g2 with rfl|g2
      · exact h1
      exact fun z1 => z1.none _ w g2
    have ke : r.transit e k := by
      rcases y with rfl|y
      · exact g1.1
      exact y.trans g1.1
    have s2 := c.good.child l l1 f g1.1.2
    have := c.good.smaller_span l1 g1.1
    obtain ⟨m,h2,o,inside⟩ := ih _ (by omega : r.spanSize k<n)
      (q:=k) (x:=v1) l1 s2 (.inr ke) g2 s1 rfl
    have con : r.contains x m := by
      rcases o with ⟨_,rfl⟩|⟨_,o⟩
      · exact b1
      exact b1.trans o
    refine ⟨m,h2,.inr ⟨z,con⟩,?_⟩
    intro h left right mark diff
    by_cases stay : r.wind x h=r.wind v1 h
    · exact inside h left right mark (fun e1 => diff (stay.trans e1))
    obtain ⟨u1,u2,v2,v3,w1,w2,cuts⟩ := d1.shift c s t left right mark nk stay
    have ne : e≠q := by
      have := u.outside i j s t
      omega
    have fin := g2.resolve_left (by omega)
    exact ⟨q,k,x,v1,⟨u1,u2,v2,v3,f,s2,w1,w2,y.resolve_left ne,g1,fin⟩,d1,
      o.under fin,cuts,stay⟩

#print axioms Core.trace_link
end Morgan.Bank.Road
