import RimVisit

/-! The exterior pair cannot block an innermost ordinary visit
when one end of the exterior pair is the parent. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y u : Nat}

theorem Rim.extreme (d : r.Rim p x y) (h : r.Outlying p)
    (t : r.NearArm p m) (c : r.Core) (b : r.InsidePass p m i j)
    (e : r.track i j 0=r.track i j r.len) :
    ¬r.betweenEnds i j (r.wall x false) ∧ ¬r.betweenEnds i j (r.wall (y+1) false) := by
  have f := d.inner t c b.toPassage
  have z := d.planar b.toVisit t.toTwig c.good e (by omega) (by omega)
  have a : ¬r.betweenEnds i j (r.wall m false) := by
    intro v
    have := b.under v
    unfold lo hi at this
    omega
  obtain ⟨w,q⟩ := d.near t c
  rcases d.outside t.toTwig h with x1|y1
  · have n := (w.resolve_right (fun r1 => r1.1.diff x1.symm)).2
    rw [n] at a
    exact ⟨a,mt z.mpr a⟩
  have n := (q.resolve_right (fun r1 => r1.1.diff y1.symm)).2
  rw [n] at a
  exact ⟨mt z.mp a,a⟩

theorem Rim.shorter (d : r.Rim p x y) (h : r.Outlying p)
    (t : r.NearArm p m) (c : r.Core) (b : r.InsidePass p m i j)
    (e : r.track i j 0=r.track i j r.len) (f : ¬r.freePair i j) :
    ∃ u v, r.InsidePass p m u v ∧ r.widthOf u v < r.widthOf i j := by
  obtain ⟨k,z,l,n1,n2,q,s,o,a⟩ := b.obstacle t.toTwig c.good t.arm f
  have bounds := d.bounds l (.inr q)
  have off := d.extreme h t c b e
  have z1 : x≠k := by
    rintro rfl
    have y1 := o.unique (d.near t c).1 t.toTwig c.good t.arm l s (.inl rfl)
    exact off.1 (y1 ▸ a)
  have z2 : k≠y := by
    rintro rfl
    have y1 := o.unique (d.near t c).2 t.toTwig c.good t.arm l s (.inr rfl)
    exact off.2 (y1 ▸ a)
  obtain ⟨u,v,w,r1⟩ := d.link t c h (by omega : x<k) (by omega : k<y) q
  have d1 : j<u ∨ v<i :=
    (b.toPassage.separate w.toPassage t.toTwig c.good t.arm).resolve_left (by omega)
  have g := b.toVisit.planar w.toVisit d1 t.toTwig c.good
  have hit : r.betweenEnds i j (r.wall (u+1) false) ∧
      r.betweenEnds i j (r.wall v false) := by
    rcases r1 with rfl|rfl
    · have e1 := o.unique w.left t.toTwig c.good t.arm l s (.inr rfl)
      subst z
      exact ⟨a,g.mp a⟩
    have e1 := o.unique w.right t.toTwig c.good t.arm l s (.inl rfl)
    subst z
    exact ⟨g.mpr a,a⟩
  refine ⟨u,v,w,?_⟩
  unfold widthOf
  unfold betweenEnds inside at hit
  omega

theorem Rim.ear (d : r.Rim p x y) (h : r.Outlying p)
    (t : r.NearArm p m) (c : r.Core)
    (cap : ∀ i j, r.InsidePass p m i j → r.track i j 0=r.track i j r.len)
    (b : r.InsidePass p m i j) : ∃ u v, r.InsidePass p m u v ∧ r.freePair u v := by
  generalize e : r.widthOf i j=n
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    by_cases q : r.freePair i j
    · exact ⟨i,j,b,q⟩
    obtain ⟨u,v,a,b1⟩ := d.shorter h t c b (cap _ _ b) q
    exact ih _ (show r.widthOf u v<n by omega) a rfl

#print axioms Rim.ear

end Morgan.Bank.Road
