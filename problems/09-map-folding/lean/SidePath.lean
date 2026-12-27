import SeparateRuns
import LatestPeel

/-! A path of descendants can leave a nonzero side only at an
immediate parent and child. The change of side is detectable from the
cut values alone. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y m : Nat}

def Beyond (r : Road) (p k : Nat) :=
  r.wind k p≠0 ∧ r.wind (k+1) p≠0

structure Escape (r : Road) (p i j : Nat) : Prop where
  upper : i<r.len
  lower : j<r.len
  step : r.straight i
  child : r.Direct i j
  starts : r.Beyond p i
  ends : ¬r.Beyond p j

theorem Beyond.at_limb (h : r.Beyond p i) (a : limb i x) :
    r.wind x p≠0 := by
  rcases a with rfl|rfl
  · exact h.1
  exact h.2

theorem Escape.door (d : r.Escape p i j) :
    ∃ x y, r.Door i j x y ∧ r.wind x p≠0 ∧ r.wind y p=0 := by
  have w : ∃ y, limb j y ∧ r.wind y p=0 := by
    by_cases v : r.wind j p=0
    · exact ⟨_,.inl rfl,v⟩
    exact ⟨_,.inr rfl,Classical.byContradiction fun h => d.ends ⟨v,h⟩⟩
  obtain ⟨y,a,b⟩ := w
  obtain ⟨x,l,u⟩ := d.child.1.covered a
  exact ⟨x,y,⟨d.upper,d.lower,d.step,d.child,l,a,u⟩,d.starts.at_limb l,b⟩

theorem Good.beyond_path (g : r.Good) (l : i<r.len) (s : r.straight i)
    (h : r.Beyond p i) (u : j<r.len) (v : r.transit i j)
    (closed : ∀ a b, r.touch i a → ¬r.Escape p a b) : r.Beyond p j := by
  generalize z : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    obtain ⟨k,m,e,t⟩ := g.first_branch u v
    have b : r.Beyond p k :=
      Classical.byContradiction fun q => closed i k (.inl rfl) ⟨l,m,s,e,h,q⟩
    rcases t with rfl|t
    · exact b
    have := g.smaller_span m e.1
    exact ih _ (by omega : r.spanSize k<n) m (g.child l m s e.1.2) b t (by
      intro a b h
      apply closed a b
      rcases h with rfl|q
      · exact .inr e.1
      exact .inr (e.1.trans q)) rfl

theorem Twig.first_active (t : r.Twig p) (c : r.Core) (f : r.FarArm p m) :
    ∃ i, i<r.len ∧ r.jump p i ∧ r.slot p m i (i+1) ∧
      ∀ k, k≤i → r.wind k p=0 := by
  obtain ⟨i,l,d,h⟩ := t.first_jump
  have zero (k : Nat) (b : k≤i) : r.wind k p=0 :=
    (t.still c (Nat.zero_le _) (fun j _ u => h j (by omega))).symm.trans (wind_zero _ _)
  have e : r.wind (i+1) p≠0 := by
    have := (t.change c).mpr d
    rwa [zero i (Nat.le_refl _)] at this
  exact ⟨i,l,d,(f.activeSide i _ l d (.inr rfl)).mp e,zero⟩

theorem Twig.beyond_zero (t : r.Twig p) (c : r.Core) (f : r.FarArm p m)
    (closed : ∀ a b, r.touch k a → ¬r.Escape p a b) (l : k<r.len) (s : r.straight k)
    (b : r.Beyond p k) (u : i<r.len) (v : r.jump p i) (a : limb i x)
    (d : r.slot p m i x) : r.wind x k=0 := by
  obtain ⟨j,w,e,h,z⟩ := t.first_active c f
  have n : j<k := Nat.lt_of_not_ge fun y => b.1 (z _ y)
  have r1 : total (r.signal k) (j+1)=0 := by
    apply no_contribution
    intro y m1 t1
    have h1 := c.good.beyond_path l s b (by omega) t1 closed
    exact h1.1 (z _ (by omega))
  rw [t.same_arm c f.arm u w v e a (.inr rfl) d h k l s,wind,crossing,
    if_neg (by omega : ¬k<j+1),r1,Int.mul_zero]

theorem Twig.asFan (t : r.Twig p) (c : r.Core) (a : r.dir p=true) : r.Fan p :=
  ⟨t.within,t.pulse,a,fun _ l d => ((t.leaves _ l d.1).ground c.active).1⟩

theorem Escape.sign (d : r.Escape p i j) (t : r.Twig p) (c : r.Core)
    (a : r.dir p=true) : r.dir i=false := by
  cases b : r.dir i
  · rfl
  obtain ⟨x,y,h,w,z⟩ := d.door
  have g := t.asFan c a
  have q := g.door c h
  have E (u : Nat) (v : u≤r.len) : r.flux p u=r.weight p*r.wind u p :=
    g.leaf_sum c v (fun _ m d1 => t.leaves _ m d1.1)
  rw [E x (h.start.bound d.upper),E y (h.foot.bound d.lower),h.start.constant d.step,
    if_pos b,z,Int.mul_zero,ite_self] at q
  exact ((Int.mul_eq_zero.mp q).elim (nonzero_weight _ _) w).elim

#print axioms Twig.beyond_zero
#print axioms Escape.sign

end Morgan.Bank.Road
