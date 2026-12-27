import ArmPressure
import OuterDescent

/-! A negative step between two leaves and its positive child have
the same two outside intervals of leaves. A zero arm on the parent
therefore suffices to test visits which miss the child. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q m x y : Nat}

theorem ClearAway.inner (z : r.ClearAway p x) (c : r.Core)
    (d : r.Door p q x y) (f : r.dir p=false) (g : r.dir q=true) :
    r.ClearAway q y := by
  intro i j s t o k l u w
  have h : p<i ∨ j<p := by
    by_cases h : p=i
    · subst p; exact (s.none _ d.lower d.next.1).elim
    by_cases h1 : p=j
    · subst p; exact (t.none _ d.lower d.next.1).elim
    apply Classical.byContradiction
    intro n
    have := (c.inner_child s t (by omega) (by omega) d.mark f d.lower d.next).2
    omega
  have a := t.within
  have e := d.differences c k (by omega) w i s.within s.pulse
  have b := (d.foot.constant (c.good.child d.upper d.lower d.mark d.next.1.2)).trans g
  have r1 := (d.start.constant d.mark).trans f
  have v := d.start
  have v1 := d.foot
  unfold limb at v v1
  simp only [pole,lowerWind,r1,b,Bool.false_eq_true,Bool.true_eq_false,if_false,
    z i j s t h k l u w,s.zero _ (d.start.bound d.upper),
    s.zero _ (d.foot.bound d.lower)] at e
  (repeat' split at e) <;> omega

theorem Residual.surround (d : r.Residual) (t : r.Twig p)
    (g : r.dir p=true) (b : limb p x) (z : r.ClearAway p x) :
    ¬r.Outlying p := by
  intro out
  obtain ⟨m,a,n⟩ := b.mate
  obtain ⟨i,j,v,q⟩ := t.both_visits d.toCore g out d.noOnly a
  exact v.no_clear d t a b (Ne.symm n) q
    (z i j (t.leaves i (Nat.lt_trans v.lt v.last) v.into)
      (t.leaves j v.last v.out) v.off)

def EnclosedBy (r : Road) (p k : Nat) :=
  ∃ i j, r.Tip i ∧ r.Tip j ∧ r.transit p i ∧ r.transit p j ∧
    i<k ∧ k<j ∧ (p<i ∨ j<p)

theorem Residual.enclosed (d : r.Residual) (t : r.Twig p)
    (b : limb p x) (z : r.ClearAway p x) :
    ∃ k, r.EnclosedBy p k ∧ r.straight k ∧ r.dir k=true ∧ r.transit k p := by
  obtain ⟨m,i,j,f,v,q,_⟩ := d.route t
  obtain ⟨k,l,u,w,g,h⟩ := v.ancestor d t f.arm b z q
  exact ⟨k,⟨i,j,t.leaves i (Nat.lt_trans v.lt v.last) v.into,
    t.leaves j v.last v.out,v.into,v.out,l,u,v.off⟩,w,g,h⟩

theorem Direct.move_up (w : r.Direct p q) (c : r.Core)
    (l : p<r.len) (s : r.straight p) (b : q<r.len)
    (u : k<r.len) (f : r.straight k) (n : k≠p)
    (h : r.transit k q) : r.transit k p :=
  (c.good.forest u l b f s h w.1 n).resolve_right (fun v => w.2 k u v h)

#print axioms Residual.enclosed
#print axioms ClearAway.inner
end Morgan.Bank.Road
