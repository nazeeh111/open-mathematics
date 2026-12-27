import NegativeReturn

/-! Retain just the positive coordinates strictly between two leaves.
When a parent and its child exchange their inside and outside cuts,
these coordinates agree unless the child itself is retained. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q h x y m : Nat}

/-- A positive straight step with a leaf on each side in input order. -/
structure Central (r : Road) (h : Nat) : Prop extends r.Branch h where
  pos : r.dir h=true
  between : ∃ i j, r.Tip i ∧ r.Tip j ∧ i<h ∧ h<j

def AgreeOnCentral (r : Road) (x y : Nat) :=
  ∀ h, r.Central h → r.wind x h=r.wind y h

def ClearCentral (r : Road) (x : Nat) :=
  ∀ h, r.Central h → r.wind x h=0

theorem Central.has_child (z : r.Central h) (c : r.Core) :
    ∃ k, k<r.len ∧ r.transit h k := by
  obtain ⟨k,l,s⟩ := c.good.has_port z.within z.pulse c.active z.pos
  exact ⟨k,l,s.1.1⟩

theorem Central.not_tip (z : r.Central h) (c : r.Core) : ¬r.Tip h :=
  fun t => Bool.noConfusion (z.pos.symm.trans (t.ground c.active).1)

theorem Door.tip_project (d : r.Door p k x y) (c : r.Core) (t : r.Tip k) :
    r.AgreeOnCentral x y := by
  intro h z
  obtain ⟨i,j,a,b,l,u⟩ := z.between
  have f := d.foot.constant t.pulse
  have g := (t.ground c.active).1
  have e := d.differences c h z.within z.pulse i a.within a.pulse
  have w := d.start.constant d.mark
  simp only [pole,lowerWind,w,f,g,Bool.false_eq_true,if_true,
    a.zero _ (d.start.bound d.upper),a.zero _ (d.foot.bound d.lower)] at e
  cases s : r.dir p
  · have o : p<i ∨ j<p := by
      have pi : p≠i := by rintro rfl;exact a.none _ d.lower d.next.1
      have pj : p≠j := by rintro rfl;exact b.none _ d.lower d.next.1
      apply Classical.byContradiction
      intro no
      have e1 := c.inner_child a b (by omega : i<p) (by omega : p<j)
        d.mark s d.lower d.next
      exact Bool.noConfusion (g.symm.trans e1.1)
    have v := d.start
    unfold limb at v
    simp only [s,Bool.false_eq_true,if_false] at e
    (repeat' split at e) <;> omega
  simpa [s] using e

theorem Door.project (d : r.Door p k x y) (c : r.Core)
    (no : ¬r.Central k) : r.AgreeOnCentral x y := by
  by_cases t : r.Tip k
  · exact d.tip_project c t
  intro h z
  obtain ⟨i,j,a,b,l,u⟩ := z.between
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,l1,u1,_,f,_⟩ := d.shift c a b l u z.pulse t ne
  exact no ⟨⟨d.lower,c.good.child d.upper d.lower d.mark d.next.1.2⟩,f,i,j,a,b,l1,u1⟩

theorem ClearCentral.interval (v : r.ClearCentral x) (c : r.Core)
    (l : x≤r.len) (s : r.Tip i) (t : r.Tip j) : r.ClearRange x i j :=
  (c.clear_iff s t l).mpr fun _ b u w f =>
    v _ ⟨⟨Nat.lt_trans u t.within,w⟩,f,i,j,s,t,b,u⟩

#print axioms Door.project
#print axioms ClearCentral.interval

end Morgan.Bank.Road
