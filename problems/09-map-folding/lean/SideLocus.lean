import SidePath

/-! Locating the transition relative to the leaves of the forest. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y u v : Nat}

theorem Escape.no_tip (d : r.Escape p i j) : ¬r.Tip i :=
  fun s => s.none _ d.lower d.child.1

theorem Escape.negative (d : r.Escape p i j) (t : r.Twig p) (c : r.Core)
    (h : r.dir i=false) :
    r.dir p=true ∧ i≠p ∧ ∀ z, r.Tip z → (z<p ↔ z<i) := by
  obtain ⟨u,v,a,b,m,e,f,w⟩ := t.around_cut c (Nat.le_of_lt d.upper) d.starts.1
  have vu : i<v := by
    by_cases q : i=v
    · subst v
      rcases f with ⟨rfl,l⟩|g
      · exact Bool.noConfusion (h.symm.trans l)
      exact (d.no_tip (t.leaves _ m g)).elim
    omega
  have at_cut (y : Nat) (l : u<y) (o : y≤v) : r.wind y p≠0 := by
    have E (z : Nat) (l1 : u<z) (m1 : z≤v) :
        r.wind (u+1) p=r.wind z p :=
      t.still c l1 (fun k b1 b2 => w k b1 (by omega))
    rw [← E _ l o,E _ a b]
    exact d.starts.1
  have no (k n : Nat) (s : r.Tip k) (s' : r.Tip n)
      (l : u≤k) (l1 : k<i) (o1 : i<n) (o : n≤v) : False := by
    obtain ⟨_,lo,hi⟩ := c.inner_child s s' l1 o1 d.step h d.lower d.child
    exact d.ends ⟨at_cut _ (by omega) (by omega),at_cut _ (by omega) (by omega)⟩
  rcases e with ⟨ep,y⟩|g
  · subst u
    have r1 := f.resolve_left (by rintro ⟨h1,_⟩; omega)
    have z := t.leaves _ m r1
    refine ⟨y,by omega,?_⟩
    intro k s
    have r2 : k<i → k<p := by
      intro b1
      exact Nat.lt_of_not_ge fun m1 => no k v s z m1 b1 vu (Nat.le_refl v)
    exact ⟨fun b1 => by omega,r2⟩
  have z := t.leaves u (by omega) g
  rcases f with ⟨ep,y⟩|g1
  · subst v
    refine ⟨y,by omega,?_⟩
    intro k s
    have r2 : k<p → k<i := by
      intro b1
      have ne : i≠k := by rintro rfl; exact d.no_tip s
      exact Nat.lt_of_not_ge fun m1 => no u k z s (Nat.le_refl u) a (by omega) (by omega)
    exact ⟨r2,fun b1 => by omega⟩
  exact (no u v z (t.leaves v m g1) (Nat.le_refl _) a vu (Nat.le_refl _)).elim

theorem Escape.positive (d : r.Escape p i j) (t : r.Twig p) (c : r.Core)
    (h : r.dir i=true) :
    r.dir p=false ∧ r.dir j=true ∧
      ((p<j ∧ ∀ z, r.Tip z → j<z) ∨ (j<p ∧ ∀ z, r.Tip z → z<j)) := by
  have a : r.dir p=false := by
    cases b : r.dir p
    · rfl
    exact Bool.noConfusion (h.symm.trans (d.sign t c b))
  obtain ⟨x,y,g,w,z⟩ := d.door
  have b := c.good.child d.upper d.lower d.step d.child.1.2
  have u : r.dir x=true := (g.start.constant d.step).trans h
  have v : r.dir j=true := by
    cases e : r.dir j
    · exact (w ((g.roof c u ((g.foot.constant b).trans e) p t.within t.pulse).symm.trans z)).elim
    rfl
  have v1 := (g.foot.constant b).trans v
  have ne : p≠j := by rintro rfl; exact Bool.noConfusion (a.symm.trans v)
  have aux (k : Nat) (s : r.Tip k) : p<j ∧ j<k ∨ k<j ∧ j<p := by
    have d1 := g.differences c p t.within t.pulse k s.within s.pulse
    have k1 : j≠k := by rintro rfl; exact Bool.noConfusion (v.symm.trans (s.ground c.active).1)
    simp only [pole,lowerWind,u,v1,if_true,Bool.true_eq_false,if_false,
      s.zero _ (g.start.bound d.upper),s.zero _ (g.foot.bound d.lower),z] at d1
    have y1 := g.foot
    unfold limb at y1
    (repeat' split at d1) <;> omega
  refine ⟨a,v,?_⟩
  rcases Nat.lt_or_gt_of_ne ne with b1|b1
  · exact .inl ⟨b1,fun k s => by have := aux k s;omega⟩
  exact .inr ⟨b1,fun k s => by have := aux k s;omega⟩

#print axioms Escape.negative
#print axioms Escape.positive
end Morgan.Bank.Road
