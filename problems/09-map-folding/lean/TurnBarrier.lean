import MixedWindow
import BranchWalls

/-! Which branches obstruct replacing a block by a turn? A retained sibling of the inner step always does. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y u w : Nat}

/-- A hinge avoiding both connectors cannot have one wall
in the annulus and the other outside the larger interval. -/
private theorem ring_wall {a b c d f h : Nat}
    (ic : inside a b c) (id : inside a b d)
    (e : inside a b f) (o : ¬inside a b h)
    (t : Apart a c f h) (v : Apart b d f h)
    (w : c≠f) (z : d≠f) : inside c d f := by
  have t1 : ¬inside a c f := fun g => o (by
    have := t.mp g
    unfold inside at *
    omega)
  have t2 : ¬inside b d f := fun g => o (by
    have := v.mp g
    unfold inside at *
    omega)
  unfold inside at *
  omega

theorem clears.flip_join (b : r.clears x y k) : r.clears y x k := by
  intro a d
  have := b a d
  unfold Apart inside at *
  omega


variable {p q x y : Nat}

/-- For a nested pair of arms, a retained transit must
enter the inner arm. This applies to descendants of any depth. -/
theorem Branch.inside_turn (t : r.Branch p) (g : r.Good)
    (m : k<r.len) (l : q<r.len) (a : r.transit p k) (b : r.transit p q)
    (n : k≠q) (s : limb p x) (e : limb q y) (d : r.contains x y)
    (h : r.clears x y k) : r.transit q k := by
  obtain ⟨u,f,w⟩ := a.both s
  have xu := s.disjoint f a.1 a.diff
  have yu := e.disjoint f (b.1.symm.trans a.1) (Ne.symm n)
  have v := f.bound m
  have j := e.bound l
  have i := s.bound t.within
  have ne := g.ne (a:=false) (b:=false) j v (.inl yu)
  have nt := g.ne (a:=true) (b:=false) j v (.inl yu)
  have ic : inside (r.wall x false) (r.wall x true) (r.wall y false) :=
    (through_wall (a:=false) g i j (s.disjoint e b.1 b.diff)).mpr d
  have id : inside (r.wall x false) (r.wall x true) (r.wall y true) :=
    (through_wall (a:=true) g i j (s.disjoint e b.1 b.diff)).mpr d
  have iv := (through_wall (a:=false) g i v xu).mpr w
  have o := g.two_limbs t.within m t.pulse a s
  have t1 := h false false
  have t2 := h true false
  apply g.thread t.within m l t.pulse a s e f d _ b.1 (g.child t.within l t.pulse b.2)
  apply (through_wall (a:=false) g j v yu).mp
  rcases f with rfl|rfl
  · have no := mt (through_wall (a:=false) g i m
      (s.disjoint (.inr rfl) a.1 a.diff)).mp (fun b => o ⟨w,b⟩)
    exact ring_wall ic id iv no t1 t2 ne nt
  have no := mt (through_wall (a:=false) g i (Nat.le_of_lt m)
    (s.disjoint (.inl rfl) a.1 a.diff)).mp (fun b => o ⟨b,w⟩)
  exact ring_wall ic id iv no t1.symm t2.symm ne nt

/-- Another child cannot lie below the inner arm. -/
theorem Branch.blocks_turn (t : r.Branch p) (g : r.Good)
    (m : k<r.len) (l : q<r.len) (a : r.Direct p k) (b : r.transit p q)
    (n : k≠q) (s : limb p x) (e : limb q y) (d : r.contains x y) :
    ¬ r.clears x y k :=
  fun h => a.2 _ l b (t.inside_turn g m l a.1 b n s e d h)

/-- In a window, agreement of coordinates on the parent
and all its children implies agreement of the group count. -/
theorem EqualOn.group_inside (a : r.EqualOn i j x y) (c : r.Core)
    (t : r.Branch p) (v : i≤p ∧ p≤j)
    (h : ∀ k, k<r.len → r.Direct p k → i≤k ∧ k≤j) :
    r.groupCut p x=r.groupCut p y := by
  have f (k) (b : i≤k ∧ k≤j) (g : r.straight k) :
      r.signedCut x k=r.signedCut y k := by rw [signedCut,signedCut,a _ b.1 b.2 g]
  unfold groupCut
  rw [f p v t.pulse]
  congr 1
  apply total_same
  intro k u
  unfold childCut
  split
  · next d => exact f k (h k u d) (c.good.child t.within u t.pulse d.1.2)
  rfl

theorem Window.group_primitive (w : r.Window i j) (c : r.Core)
    (b : i<j) (t : r.Branch p) (v : i≤p ∧ p≤j) (f : r.Member p i)
    (h : ∀ k, k<r.len → r.Direct p k → i≤k ∧ k≤j)
    (o : ∀ k, i<k → k<j → ¬r.Member p k) :
    r.PrimitiveWindow i j := by
  have l := w.bound
  refine ⟨w,b,?_⟩
  intro x d u a
  have q := t.fixed_group c d (by omega : x≤r.len) (fun k g n => o k g (by omega))
  exact f.move c t (by omega) (q.trans (a.group_inside c t v h))

#print axioms Branch.blocks_turn
#print axioms Window.group_primitive
end Morgan.Bank.Road
