import BandClip

/-! When the first and last visits of a group enclose its entire subtree, the shortcut is physical. A mixed pair gives a turn and two negative children give disjoint columns. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y : Nat}

theorem Direct.excludes_sibling (v : r.Direct p i) (w : r.Direct p j)
    (c : r.Core) (b : r.Branch p) (l : i<r.len) (m : j<r.len) (n : i≠j)
    (q : limb i x) (f : limb j y) : ¬r.contains x y := by
  intro t
  have s := c.good.child b.within l b.pulse v.1.2
  obtain ⟨k,u,d⟩ := v.1.covered q
  have e := c.good.uniform l m s (v.1.1.symm.trans w.1.1)
    ⟨Ne.symm n,w.2 i l v.1⟩ q
  apply c.good.two_limbs b.within m b.pulse w.1 u
  rcases f with rfl|rfl
  · exact ⟨d.trans t,d.trans (e.mp t)⟩
  exact ⟨d.trans (e.mpr t),d.trans t⟩

theorem Member.page (v : r.Member p i) : p%2=i%2 := by
  rcases v with ⟨rfl,_⟩|v
  · rfl
  exact v.1.1.1

theorem GroupRange.join_ends (v : r.GroupRange p i j) (c : r.Core) :
    r.bridge i (j+1) ∧
    ((r.dir i=false ∧ r.dir j=false) ∨ (r.dir i≠r.dir j ∧ r.read i (j+1)=2)) := by
  have l := (v.window c).lt
  have b := v.bound
  have m : i<r.len := by omega
  have a := v.first.page.symm.trans v.last.page
  have e : r.side (j+1)= !r.side i := by
    rw [c.good.flip b,c.good.onSame (Nat.le_of_lt m) (Nat.le_of_lt b) a]
  by_cases h : r.dir i = r.dir j
  · have t : r.Port p i ∧ r.Port p j := by
      rcases v.first with ⟨rfl,f⟩|s <;> rcases v.last with ⟨z,g⟩|t
      · omega
      · exact Bool.noConfusion (f.symm.trans (h.trans t.2))
      · rw [← z] at h
        exact Bool.noConfusion (g.symm.trans (h.symm.trans s.2))
      exact ⟨s,t⟩
    refine ⟨?_,.inl ⟨t.1.2,t.2.2⟩⟩
    apply c.good.disjoint_bridge (Nat.le_of_lt m) b _ (h.trans (v.window c).last) e
    exact c.good.separate_columns (by omega) b (by omega)
      (t.1.1.excludes_sibling t.2.1 c v.step m b (by omega) (.inl rfl) (.inr rfl))
      (t.2.1.excludes_sibling t.1.1 c v.step b m (by omega) (.inr rfl) (.inl rfl))
  obtain ⟨_,_,z⟩ := (v.window c).mixed c h
  have t : r.Contact i (j+1) := by
    rcases z with ⟨s,d⟩|⟨s,d⟩
    · have g : r.dir (j+1)=false := by
        rw [← (show r.dir j=r.dir (j+1) from (v.window c).last)]
        cases y : r.dir j <;> simp [s,y] at h ⊢
      exact c.good.contact (Nat.le_of_lt m) b e s g d
    have g : r.dir i=false := by cases y : r.dir i <;> simp [s,y] at h ⊢
    exact (c.good.contact b (Nat.le_of_lt m) (by rw [e,Bool.not_not])
      ((show r.dir j=r.dir (j+1) from (v.window c).last).symm.trans s) g d).reverse
  exact ⟨t.to_out,.inr ⟨h,t.mark⟩⟩

theorem Rim.group_clip (f : r.Rim p i j) (v : r.GroupRange p i j) (c : r.Core) :
    r.Clip i (j+1) := by
  have u := v.bound
  have l := (v.window c).lt
  have m : i<r.len := by omega
  have b := v.step
  have h := v.first.page.symm.trans v.last.page
  have w := c.good.onSame (Nat.le_of_lt m) (Nat.le_of_lt u) h
  refine ⟨by omega,u,by omega,by rw [c.good.flip u,w],(v.join_ends c).1,?_⟩
  intro k o a z v1 v2
  have d : ¬r.touch p k := by
    rcases z with h|h
    · exact f.left _ h
    exact f.right _ h o
  have e : r.clearOf k p := ⟨fun e => d (.inl e.symm),fun e => d (.inr e)⟩
  have r1 := c.good.faceTogether (a:=v2) (b:=v1) b.within m o b.pulse
    (v.first.page.trans a.symm) e f.first
  have r2 := c.good.faceTogether (a:=v2) (b:=v1) b.within u o b.pulse
    (v.first.page.trans a.symm) e f.last
  apply swap (r1.1.symm.trans r2.2) <;> apply c.good.ne <;>
    first | omega | exact .inl (by omega)

theorem Rim.shorten_group (f : r.Rim p i j) (v : r.GroupRange p i j)
    (a : r.BandWindow i j) (c : r.Core) (ih : ActiveBefore r.len) : r.Paper := by
  have q := f.group_clip v c
  rcases (v.join_ends c).2 with ⟨s,t⟩|⟨s,t⟩
  · exact a.flat q c s t ih
  exact a.nest q c s t ih

#print axioms Rim.shorten_group
end Morgan.Bank.Road
