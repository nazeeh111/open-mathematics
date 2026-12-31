import InternalOmission
import PortRise

/-! Only the shape of the split relation is relevant in this file.
Every positive straight step in a core has a negative child. In a chain
this child is unique. Closing the intervening path forces zero charge. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p : Nat}

/-- Fork-freeness of the ray order, using the actual physical pages. -/
def LinearRays (r : Road) : Prop :=
  ∀ p i j, r.Branch p → i<r.len → j<r.len → r.transit p i → r.transit p j →
    i=j ∨ r.transit i j ∨ r.transit j i

theorem LinearRays.unique (f : r.LinearRays) (h : r.Branch p)
    (l : i<r.len) (m : j<r.len) (a : r.Direct p i) (b : r.Direct p j) :
    i=j := by
  rcases f p i j h l m a.1 b.1 with t|t|t
  · exact t
  · exact False.elim (b.2 _ l a.1 t)
  exact False.elim (a.2 _ m b.1 t)

theorem LinearRays.child (f : r.LinearRays) (c : r.Core)
    (h : r.Branch p) (d : r.dir p=true) : ∃ j, r.Single p j := by
  obtain ⟨j,m,t⟩ := c.good.has_port h.within h.pulse c.active d
  have q (k : Nat) (l : k<r.len) (v : r.Direct p k) : k=j :=
    f.unique h l m v t.1
  exact ⟨j,⟨⟨h.within,m,h.pulse,d,t,fun k l a => q k l a.1⟩,q⟩⟩

theorem Simple.zero_charge (d : r.Simple i j) (c : r.Core) (l : i<j) :
    r.middleCharge i j=0 := by
  have w := d.nested c l
  have rise : r.level j=r.level i+1 :=
    d.elim (fun b => (b.rise c).1 l) (fun b => (b.rise c).2 l)
  have h := height_bridge w.loop.dist w.pulse
  have a : turn (r.letters (i+1) (j-(i+1)))=1 := by omega
  have b : turn (r.arcLoop i j).word=2 := by
    rw [w.loop.word,turn_app,turn_cons,a,w.inner];rfl
  have e := (w.loop.circuit c.good).balanced b
  have u : (r.arcLoop i j).dir 0=r.dir (i+1) := by
    change r.dir (midIndex i j 0)=_
    rw [w.loop.start]
  rw [w.loop.word,w.inner,u,flow_app] at e
  have t := (mark_track (r.marks_first (i+1) (j-(i+1))) (r.level (i+1))).energy_eq
  rw [grade_pos] at t
  unfold middleCharge
  rw [← t]
  simpa [flow,DiskWords.unit] using e

theorem Simple.usable (d : r.Simple i j) (c : r.Core) (l : i<j) :
    r.UsableEnds i j :=
  .inr ⟨(d.nested c l).equal,d.elim (fun b => (b.rise c).1 l)
    (fun b => (b.rise c).2 l),d.zero_charge c l⟩

#print axioms LinearRays.child
#print axioms Simple.zero_charge
#print axioms Simple.usable
end Morgan.Bank.Road
