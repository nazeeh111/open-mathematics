import PathChange

/-! If the entering child is negative, its parent stands strictly
between the chosen branching step and every leaf. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y : Nat}

def Nearer (r : Road) (p i : Nat) :=
  (p<i ∧ ∀ z, r.Tip z → i<z) ∨ (i<p ∧ ∀ z, r.Tip z → z<i)

theorem Nearer.live (n : r.Nearer p i) (t : r.Twig p) (c : r.Core)
    (g : r.dir p=true) (l : i<r.len) : r.Beyond p i := by
  have v := (t.change c).mpr (show r.jump p p from .inl ⟨rfl,g⟩)
  have b := t.within
  have eq : r.wind i p=r.wind (i+1) p := by
    apply t.still c (by omega)
    intro k u w h
    have e : i=k := by omega
    subst k
    rcases h with f|f
    · rcases n with n|n <;> have := f.1 <;> omega
    have z := t.leaves i l f
    rcases n with n|n <;> have := n.2 i z <;> omega
  suffices m : r.wind i p≠0 from ⟨m,eq ▸ m⟩
  intro z
  apply v
  rcases n with ⟨p1,h⟩|⟨p1,h⟩
  · have w (k : Nat) (o : k<i) : ¬r.transit p k :=
      fun d => by have := h k (t.leaves k (by omega) d);omega
    have a : r.wind (p+1) p=r.wind i p := t.still c p1 (by
      intro k l1 l2 u
      exact w k l2 (u.resolve_left (by rintro ⟨e,_⟩; omega)))
    have e := t.still c (Nat.zero_le p) (by
      intro k _ l1 u
      exact w k (by omega) (u.resolve_left (by rintro ⟨e,_⟩; omega)))
    rw [a,z,← e,wind_zero]
  have w (k : Nat) (u : i≤k) (o : k<r.len) : ¬r.transit p k :=
    fun d => by have := h k (t.leaves k o d);omega
  have a : r.wind i p=r.wind p p := t.still c (Nat.le_of_lt p1) (by
    intro k l1 l2 u
    exact w k l1 (by omega) (u.resolve_left (by rintro ⟨e,_⟩; omega)))
  have e : r.wind (p+1) p=r.wind r.len p := t.still c b (by
    intro k l1 l2 u
    exact w k (by omega) l2 (u.resolve_left (by rintro ⟨e,_⟩; omega)))
  rw [← a,z,e,wind_end b]

theorem Entry.negative (d : r.Entry p i j) (t : r.Twig p) (c : r.Core)
    (h : r.dir j=false) (neq : i≠p) :
    r.dir p=false ∧ r.dir i=false ∧ r.Nearer p i := by
  obtain ⟨x,y,f,w,z⟩ := d.door
  have g := c.good.child d.upper d.lower d.step d.child.1.2
  have f1 := (f.foot.constant g).trans h
  have v : r.dir i=false := by
    cases e : r.dir i
    · rfl
    exact (z ((f.roof c ((f.start.constant d.step).trans e) f1 p t.within t.pulse).trans w)).elim
  have v1 := (f.start.constant d.step).trans v
  have aux (k : Nat) (s : r.Tip k) : p<i ∧ i<k ∨ k<i ∧ i<p := by
    have d1 := f.differences c p t.within t.pulse k s.within s.pulse
    have k1 : i≠k := by rintro rfl; exact d.nontip s
    simp only [pole,lowerWind,v1,f1,if_true,Bool.false_eq_true,if_false,
      s.zero _ (f.start.bound d.upper),s.zero _ (f.foot.bound d.lower),w] at d1
    have y1 := f.start
    unfold limb at y1
    (repeat' split at d1) <;> omega
  have n : r.Nearer p i := by
    rcases Nat.lt_or_gt_of_ne neq with b1|b1
    · exact .inr ⟨b1,fun k s => by have := aux k s;omega⟩
    exact .inl ⟨b1,fun k s => by have := aux k s;omega⟩
  refine ⟨?_,v,n⟩
  cases b1 : r.dir p
  · rfl
  exact (d.starts (n.live t c b1 d.upper)).elim

#print axioms Entry.negative

end Morgan.Bank.Road
