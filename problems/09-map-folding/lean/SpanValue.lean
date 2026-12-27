import VisitInterior

/-! Call a value constant between leaves when its straight-step
coordinates agree on every interval bounded by two leaves. This
condition is independent of the choice of additive constant. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y : Nat}

def LevelSpan (r : Road) (f : Nat → Int) :=
  ∀ i j, r.Tip i → r.Tip j → ∀ k, i≤k → k≤j → r.straight k → f k=f i

def OuterStep (r : Road) (p : Nat) :=
  ∀ i j, r.Tip i → r.Tip j → p<i ∨ j<p

theorem LevelSpan.congr {f g : Nat → Int} (h : r.LevelSpan f)
    (e : r.SameDifferences f g) : r.LevelSpan g := by
  intro i j s t k a b q
  have := e k (by have := t.within;omega) q i s.within s.pulse
  rw [h i j s t k a b q] at this
  omega

theorem LevelSpan.zero (h : r.LevelSpan (r.wind x)) (l : x≤r.len)
    (s : r.Tip i) (t : r.Tip j) (a : i≤k) (b : k≤j) (q : r.straight k) :
    r.wind x k=0 :=
  (h i j s t k a b q).trans (s.zero x l)

theorem Tip.not_outer (t : r.Tip p) : ¬r.OuterStep p := by
  intro h
  have := h p p t t
  omega

theorem OuterStep.switch (o : r.OuterStep p) (a : limb p m)
    {b d : Bool} (z : r.LevelSpan (r.pole m b)) : r.LevelSpan (r.pole m d) := by
  intro i j s t k f g e
  have h := z i j s t k f g e
  have u := o i j s t
  unfold limb at a
  unfold pole lowerWind at h ⊢
  (repeat' split at h) <;> (repeat' split) <;> omega

theorem pole_eq {b : Bool} (e : r.dir m=b) : r.pole m b=r.wind m := by
  funext i
  exact if_pos e

theorem OuterStep.inside (o : r.OuterStep p) (a : limb p m)
    (z : r.LevelSpan (r.wind m)) : r.LevelSpan (r.pole m true) :=
  o.switch a (b:=r.dir m) (by rw [pole_eq rfl]; exact z)

theorem OuterStep.past (o : r.OuterStep p) (a : limb p m)
    (z : r.LevelSpan (r.pole m false)) : r.LevelSpan (r.wind m) := by
  simpa only [pole_eq (m:=m) (r:=r) rfl] using o.switch (d:=r.dir m) a z

theorem Door.transfer (d : r.Door p k x y) (c : r.Core)
    (z : r.LevelSpan (r.pole x true)) : r.LevelSpan (r.pole y false) :=
  z.congr (d.differences c)

theorem OuterStep.child (o : r.OuterStep p) (c : r.Core)
    (l : p<r.len) (s : r.straight p) (_u : k<r.len) (e : r.Direct p k)
    (non : ¬r.Tip k) (d : r.dir k=true) : r.OuterStep k := by
  intro i j f g
  have a : k≠i := by rintro rfl;contradiction
  have b : k≠j := by rintro rfl;contradiction
  apply Classical.byContradiction
  intro q
  have := (c.inner_positive f g (by omega) (by omega) d l s e).2
  have := o i j f g
  omega

theorem OuterStep.next (o : r.OuterStep p) (c : r.Core) (l : p<r.len)
    (s : r.straight p) (a : limb p m) (v : r.LevelSpan (r.wind m))
    (u : k<r.len) (e : r.Direct p k) :
    ∃ y, limb k y ∧ r.LevelSpan (r.wind y) := by
  obtain ⟨y,b,t⟩ := e.1.both a
  have d : r.Door p k m y := ⟨l,u,s,e,a,b,t⟩
  have z := d.transfer c (o.inside a v)
  refine ⟨y,b,?_⟩
  cases f : r.dir k
  · have w := b.constant (c.good.child l u s e.1.2)
    rwa [pole_eq (w.trans f)] at z
  have non : ¬r.Tip k := fun h => Bool.noConfusion (f.symm.trans (h.ground c.active).1)
  exact (o.child c l s u e non f).past b z

#print axioms OuterStep.next

end Morgan.Bank.Road
