import LocalTrace
import OpenSide

/-! If the aligned steps are consecutive, at most one arm sees a
change. A nonzero value on the other arm has to be explained
by a different link or a step above the terminal. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q x y h m : Nat}

theorem slot.single (d : r.slot e x p m) (f : r.slot e x p y)
    (c : r.Core) (u : r.OuterBranch e) (t : r.Twig p) (r1 : limb e x)
    (a : limb p m) (b : limb p y) : m=y := by
  rcases d with ⟨v,v1⟩|⟨g,g1⟩ <;> rcases f with ⟨w,w1⟩|⟨h,h1⟩
  · omega
  · exact (h.diff v).elim
  · exact (g.diff w).elim
  have v := c.good.two_limbs u.within t.within u.pulse g r1
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact (v ⟨g1,h1⟩).elim |
    exact (v ⟨h1,g1⟩).elim

theorem Core.arm_shift (c : r.Core) (u : r.OuterBranch e) (a : e=0 ∨ e=r.len-1)
    (t : r.Twig p) (v : r.touch e p) (l : limb p m) (s : r.Tip i) (w : r.Tip j)
    (o : p<i ∨ j<p) (h1 : i<h) (h2 : h<j) (h3 : r.straight h) (z : r.wind m h≠0) :
    r.transit h e ∨ r.Straddled e p m i j h := by
  have pick : ∃ x, limb e x ∧ r.slot e x p m := by
    rcases v with f|f
    · subst e;exact ⟨_,l,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨x,b,g⟩ := f.covered l
    exact ⟨x,b,.inr ⟨f,g⟩⟩
  obtain ⟨x,b,g⟩ := pick
  obtain ⟨y,d,f,ty⟩ := c.trace_link s w u t.within o
    (by intro q;obtain ⟨k,r1,h4⟩ := t.some;exact q.none _ r1 h4) v b
  have my := g.single f c u t b l d
  subst y
  by_cases r1 : r.transit h e
  · exact .inl r1
  have te := u.outside i j s w
  have b1 : h≠e := by omega
  have e1 : r.wind x h=0 := by
    rcases a with a|a
    · subst e
      exact (stationary r b (.inl rfl) b1 r1).trans (wind_zero r h)
    have G := c.ends.1
    have := w.within
    exact (stationary r b (.inr (by omega : r.len=e+1)) b1 r1).trans (wind_end (by omega))
  exact .inr (ty h h1 h2 h3 (fun he => z (he.symm.trans e1)))

theorem Door.away (d : r.Door q k x y) (c : r.Core) (b : r.BareLink q k)
    (w : r.dir q=false) (l : h<r.len) (u : r.straight h) (a : Cuts h x y)
    (z : r.wind x h≠r.wind y h) : ¬facing q k y := by
  intro side
  have f := d.start
  have g : h=q := by
    have := b h l u
    unfold Cuts at a
    unfold facing at side
    unfold limb at f
    omega
  subst h
  exact z (b.parent c d.upper d.lower d.mark w f side)

#print axioms Core.arm_shift
#print axioms Door.away
end Morgan.Bank.Road
