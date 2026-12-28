import PositiveEntry
import NegativeEntry

/-! There are two visits to the gap containing the lowest
nonleaf, on opposite sides of the obstructing link in the forest.
Neither is the original end. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q m x y : Nat}

def SameGap (r : Road) (p x : Nat) :=
  ∀ z, r.Tip z → (z<p ↔ z<x)

theorem Nearer.gap (d : r.Nearer p x) : r.SameGap p x := by
  intro z t
  rcases d with ⟨l,h⟩|⟨l,h⟩ <;> have := h z t <;> omega

theorem Nearer.internal (d : r.Nearer p x) (l : p<r.len) (s : r.Tip i)
    (g : e=0 ∨ e=r.len-1) : e≠x := by
  have := s.within
  rcases d with ⟨w,h⟩|⟨w,h⟩ <;> have := h i s <;> omega

def ByGap (r : Road) (p x : Nat) := r.SameGap p x ∧
  (r.dir p=true → r.Beyond p x) ∧ (r.dir p=false → r.Nearer p x)

theorem HitPair.before (z : r.HitPair e p i j q k)
    (c : r.Core) (t : r.Twig p) (u : r.OuterBranch e)
    (g : e=0 ∨ e=r.len-1) (s : r.Tip j) (h : r.Beyond p q) :
    ∃ x, x<r.len ∧ r.transit e x ∧ r.transit x q ∧ r.dir x=r.dir p ∧ r.ByGap p x := by
  obtain ⟨a,b,r1,d,r2⟩ := c.good.enter_to u.within u.pulse
    (not_beyond_end r g c.ends.1 t.within) (Nat.lt_trans z.qright s.within) z.start h
  have aq : r.transit a q := by
    rcases r2 with rfl|v
    · exact d.child.1
    exact d.child.1.trans v
  have ap : a≠p := (aq.trans z.above).diff
  cases w : r.dir b
  · obtain ⟨p0,h1,h2⟩ := d.negative t c w ap
    exact ⟨a,d.upper,r1.resolve_left (h2.internal t.within s g),aq,h1.trans p0.symm,h2.gap,
      fun w1 => by simp [p0] at w1,fun _ => h2⟩
  obtain ⟨p0,_,h1⟩ := d.positive t c w
  have bq : b≠q := by rintro rfl;exact Bool.noConfusion (w.symm.trans z.qsign)
  refine ⟨b,d.lower,?_,r2.resolve_left bq,w.trans p0.symm,h1,fun _ => d.ends,
    fun w1 => by simp [p0] at w1⟩
  rcases r1 with rfl|r1
  · exact d.child.1
  exact r1.trans d.child.1

theorem HitPair.after (z : r.HitPair e p i j q k)
    (c : r.Core) (t : r.Twig p) (s : r.Tip j) (h : r.Beyond p k) :
    ∃ y, y<r.len ∧ r.transit k y ∧ r.transit y p ∧ r.dir y≠r.dir p ∧ r.ByGap p y := by
  obtain ⟨a,b,r1,d,r2⟩ := c.good.leave_to (Nat.lt_trans z.kright s.within)
    z.kmark h t.within z.finish (t.not_beyond c)
  cases w : r.dir a
  · obtain ⟨p0,_,h1⟩ := d.negative t c w
    have ka : k≠a := by rintro rfl;exact Bool.noConfusion (w.symm.trans z.ksign)
    refine ⟨a,d.upper,r1.resolve_left ka,?_,by simp [w,p0],h1,fun _ => d.starts,
      fun w1 => by simp [p0] at w1⟩
    rcases r2 with rfl|r2
    · exact d.child.1
    exact d.child.1.trans r2
  obtain ⟨p0,b1,h1⟩ := d.positive t c w
  have bp : r.dir b≠r.dir p := by simp [p0,b1]
  refine ⟨b,d.lower,?_,r2.resolve_left (fun f => bp (congrArg r.dir f)),bp,Nearer.gap h1,
    fun w1 => by simp [p0] at w1,fun _ => h1⟩
  rcases r1 with rfl|r1
  · exact d.child.1
  exact r1.trans d.child.1

#print axioms HitPair.before
#print axioms HitPair.after

end Morgan.Bank.Road
