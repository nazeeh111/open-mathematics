import VisitInterior

/-! When the parent is positive, the arm opposite the excursions
marks the zero side at every contact. On this arm all contacts
except the two extreme ones are paired by ordinary visits. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y u v : Nat}

structure NearArm (r : Road) (p m : Nat) : Prop extends r.Twig p where
  pos : r.dir p=true
  arm : limb p m
  zero : ∀ k x, k<r.len → r.touch p k → limb k x →
    (r.wind x p=0 ↔ r.slot p m k x)

theorem touch.jump_of (h : r.touch p i) (a : r.dir p=true) : r.jump p i :=
  h.imp_left fun q => ⟨q,a⟩

theorem Twig.near (t : r.Twig p) (c : r.Core) (a : r.dir p=true) :
    ∃ m, r.NearArm p m := by
  obtain ⟨i,l,v,q⟩ := t.first_jump
  obtain ⟨m,b,s⟩ := v.slot_of (x:=i) (.inl rfl)
  obtain ⟨z,d,h⟩ := v.slot_of (x:=i+1) (.inr rfl)
  have w : m≠z := by
    intro e;subst z
    have := s.unique h t c.good b l (.inl rfl) (.inr rfl)
    omega
  have y : r.wind i p=0 := (t.still c (Nat.zero_le _) (fun j _ u => q j u)).symm.trans
    (wind_zero _ _)
  have u : r.wind (i+1) p≠0 := by
    have := (t.change c).mpr v
    omega
  refine ⟨m,t,a,b,?_⟩
  intro k x o e j
  have r0 := e.jump_of a
  constructor
  · intro f
    obtain ⟨y1,b1,s1⟩ := r0.slot_of j
    by_cases r1 : y1=m
    · subst y1;exact s1
    have r2 : y1=z := by unfold limb at b d b1;omega
    subst y1
    exact (u ((t.same_arm c d o l r0 v j (.inr rfl) s1 h p t.within t.pulse).symm.trans f)).elim
  intro e1
  exact (t.same_arm c b o l r0 v j (.inl rfl) e1 s p t.within t.pulse).trans y

theorem NearArm.pass (t : r.NearArm p m) (c : r.Core)
    (l : x<u) (h : u≤y) (b : y<r.len) (a : r.touch p x) (d : r.touch p y)
    (z : r.wind u p=0) :
    ∃ i j, r.Passage p m i j ∧ i<u ∧ u≤j := by
  obtain ⟨i,l1,f,e⟩ := last_before (r.touch p) (n:=u) ⟨x,l,a⟩
  obtain ⟨j,⟨v,w,g⟩,q⟩ := pick_first (fun j => u≤j ∧ j<r.len ∧ r.touch p j) ⟨y,h,b,d⟩
  have none (k : Nat) (a1 : i<k) (b1 : k<j) : ¬r.touch p k := by
    intro r1
    by_cases a2 : k<u
    · have := e k a2 r1;omega
    exact q k b1 ⟨by omega,by omega,r1⟩
  have b1 := t.toTwig.still c l1 (fun k y1 y2 w1 => none k y1 (by omega) w1.hit)
  have b2 := t.toTwig.still c v (fun k y1 y2 w1 => none k (by omega) y2 w1.hit)
  refine ⟨i,j,⟨⟨by omega,w,f,g,none⟩,?_,?_⟩,l1,v⟩
  · exact (t.zero i _ (by omega) f (.inr rfl)).mp (b1.trans z)
  exact (t.zero j _ w g (.inl rfl)).mp (b2.symm.trans z)

theorem NearArm.local_pass (t : r.NearArm p m) (c : r.Core)
    (l : x<k) (h : k<y) (b : y<r.len) (a : r.touch p x) (d : r.touch p y)
    (e : r.transit p k) : ∃ i j, r.Passage p m i j ∧ (i=k ∨ j=k) := by
  obtain ⟨u,o,w⟩ := e.both t.arm
  have z := (t.zero k u (by omega) (.inr e) o).mpr (.inr ⟨e,w⟩)
  unfold limb at o
  obtain ⟨i,j,f,l1,u1⟩ := t.pass c (by omega : x<u) (by omega : u≤y) b a d z
  have q : ¬(i<k ∧ k<j) := fun r1 => f.gap _ r1.1 r1.2 (.inr e)
  exact ⟨i,j,f,by omega⟩

#print axioms NearArm.local_pass

end Morgan.Bank.Road
