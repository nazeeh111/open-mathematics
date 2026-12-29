import GroupVisits

/-! Any strictly internal block contained between two leaves preserves the terminal family, even if one or both boundary steps have descendants. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y : Nat}

/-- Both bounding leaves may be outside the interval to be replaced. -/
def InBand (r : Road) (i j : Nat) :=
  ∃ x y, r.Tip x ∧ r.Tip y ∧ x ≤ i ∧ j ≤ y

theorem InBand.inner (b : r.InBand i j) (c : r.Core) (l : i≤k) (u : k≤j)
    (s : r.straight k) (t : r.dir k = true) : r.Central k := by
  obtain ⟨x,y,a,d,g,h⟩ := b
  have z := d.within
  have n : k≠x := by rintro rfl; exact Bool.noConfusion (t.symm.trans (a.ground c.active).1)
  have m : k≠y := by rintro rfl; exact Bool.noConfusion (t.symm.trans (d.ground c.active).1)
  exact ⟨⟨by omega,s⟩,t,x,y,a,d,by omega,by omega⟩

theorem EndFamily.off_band (f : r.EndFamily p) (c : r.Core) (b : r.InBand i j)
    (l : 0<i) (v : j+1<r.len) : p<i ∨ j<p := by
  rcases f.shape with ⟨e,_⟩|⟨e,_⟩|⟨e,z,_⟩
  · omega
  · omega
  obtain ⟨x,y,s,t,g,h⟩ := b
  have a : p≠x := by rintro rfl;exact s.none _ c.ends.1 z.1.1
  have d : p≠y := by rintro rfl;exact t.none _ c.ends.1 z.1.1
  apply Classical.byContradiction
  intro no
  have := (c.inner_child s t (by omega) (by omega) f.step e c.ends.1 z.1).2.1
  omega

theorem EndFamily.child_off_band (f : r.EndFamily p) (c : r.Core)
    (b : r.InBand i j) (l : 0<i) (v : j+1<r.len)
    (u : k<r.len) (d : r.Direct p k) : k<i ∨ j<k := by
  cases y : r.dir k
  · have := f.ports u ⟨d,y⟩
    omega
  apply Classical.byContradiction
  intro no
  have t := b.inner c (show i≤k by omega) (show k≤j by omega)
    (c.good.child f.bound u f.step d.1.2) y
  obtain ⟨x,z,s,h,a,g⟩ := t.between
  obtain ⟨u',w,o⟩ := c.inner_positive s h a g y f.bound f.step d
  rcases f.shape with ⟨e,_⟩|⟨e,_⟩|⟨_,t',_⟩
  · omega
  · have := h.within
    omega
  have := (c.inner_child s h w o f.step u' c.ends.1 t'.1).2.1
  omega

theorem Clip.family_core (d : r.Clip i (j+1)) (c : r.Core) (l : 0<i) (v : j+1<r.len)
    (s : r.straight i) (t : r.straight j) (a : r.InBand i j)
    (w : turn (r.letters i (j+1-i))=riseOf (r.read i (j+1))) :
    (r.clipped i (j+1)).Core := by
  have b := d.active_grade (d.level_grade w) s t c.good c.active
  have u : i+1 < (r.clipped i (j+1)).len := by simp only [clipped];omega
  have z : takeIndex i (j+1) 0=0 := if_pos (Nat.zero_le _)
  have e := d.last_index
  refine ⟨d.good c.good,b,?_,⟨by omega,?_⟩,by omega,?_⟩
  · rw [d.same_straight (by omega) (by omega),z]
    exact c.first
  · let m := (r.clipped i (j+1)).len - 1
    have a : m < (r.clipped i (j+1)).len := by unfold m;omega
    have f : m ≠ i := by unfold m;omega
    have y := (d.plain a f).1
    rw [show m+1=(r.clipped i (j+1)).len by unfold m;omega,e] at y
    rw [d.same_straight a f,show takeIndex i (j+1) m=r.len-1 by omega]
    exact c.ends.2
  intro k g o _ h
  have m : 0 < takeIndex i (j+1) k := by have := d.strict g;omega
  have n : takeIndex i (j+1) k < r.len := by have := d.strict o;omega
  obtain ⟨p,f⟩ := c.endFamily
  apply f.crosses c m n (d.balance_outside c.active b (Nat.le_of_lt o) h
    f.bound f.step (f.off_band c a l v))
  intro q l1 w0
  exact d.balance_outside c.active b (Nat.le_of_lt o) h l1
    (c.good.child f.bound l1 f.step w0.1.2) (f.child_off_band c a l v l1 w0)


#print axioms Clip.family_core
end Morgan.Bank.Road
