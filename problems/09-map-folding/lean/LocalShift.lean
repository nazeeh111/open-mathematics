import GapChain

/-! Test one straight-step coordinate along a link. A change between
two leaves occurs only on a negative-to-positive link in the same
interval. The two aligned columns must straddle the step. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y h : Nat}

/-- The cut between columns h and h+1 separates x and y. -/
def Cuts (h x y : Nat) := x≤h ∧ h<y ∨ y≤h ∧ h<x

theorem Door.shift (d : r.Door q k x y) (c : r.Core)
    (s : r.Tip i) (t : r.Tip j) (l : i<h) (u : h<j) (m : r.straight h)
    (n : ¬r.Tip k) (z : r.wind x h≠r.wind y h) :
    i<q ∧ q<j ∧ i<k ∧ k<j ∧ r.dir q=false ∧ r.dir k=true ∧ Cuts h x y := by
  have w := t.within
  have b := d.differences c h (by omega) m i s.within s.pulse
  have y1 := c.good.child d.upper d.lower d.mark d.next.1.2
  have y2 := d.start.constant d.mark
  have y3 := d.foot.constant y1
  have ax := d.start
  have ay := d.foot
  unfold limb at ax ay
  have a : i<q ∧ q<j ∧ r.dir q=false ∨ i<k ∧ k<j ∧ r.dir k=true := by
    apply Classical.byContradiction
    intro no
    have n1 : q≠i := by rintro rfl;exact s.none _ d.lower d.next.1
    have n2 : k≠i := by rintro rfl;exact n s
    have bx : r.pole x true h-r.pole x true i=r.wind x h := by
      simp only [pole,lowerWind,y2,s.zero _ (d.start.bound d.upper)]
      cases f : r.dir q
      · have outside : q<i ∨ j≤q := by
          by_cases g : q<i
          · exact .inl g
          exact .inr (Nat.le_of_not_gt fun o => no (.inl ⟨by omega,o,f⟩))
        simp only [Bool.false_eq_true,if_false]
        (repeat' split) <;> omega
      simp
    have by1 : r.pole y false h-r.pole y false i=r.wind y h := by
      simp only [pole,lowerWind,y3,s.zero _ (d.foot.bound d.lower)]
      cases f : r.dir k
      · simp
      have outside : k<i ∨ j≤k := by
        by_cases g : k<i
        · exact .inl g
        exact .inr (Nat.le_of_not_gt fun o => no (.inr ⟨by omega,o,f⟩))
      simp only [Bool.true_eq_false,if_false]
      (repeat' split) <;> omega
    exact z (bx.symm.trans (b.trans by1))
  have g : i<q ∧ q<j ∧ i<k ∧ k<j ∧ r.dir q=false ∧ r.dir k=true := by
    rcases a with ⟨o,v,w1⟩|⟨o,v,w2⟩
    · obtain ⟨w2,c1,c2⟩ := c.inner_child s t o v d.mark w1 d.lower d.next
      exact ⟨o,v,c1,c2,w1,w2⟩
    obtain ⟨w1,c1,c2⟩ := c.inner_positive s t o v w2 d.upper d.mark d.next
    exact ⟨c1,c2,o,v,w1,w2⟩
  obtain ⟨a1,a2,a3,a4,w1,w2⟩ := g
  refine ⟨a1,a2,a3,a4,w1,w2,?_⟩
  simp only [pole,lowerWind,y2,y3,s.zero _ (d.start.bound d.upper),
    s.zero _ (d.foot.bound d.lower),w1,w2,Bool.false_eq_true,Bool.true_eq_false,
    if_false,if_true,if_pos (by omega : i<x),if_pos (by omega : i<y)] at b
  unfold Cuts
  (repeat' split at b) <;> omega

#print axioms Door.shift

end Morgan.Bank.Road
