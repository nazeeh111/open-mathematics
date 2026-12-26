import StripBoundary

namespace Morgan.Comb
open Sweep Disk Arches

variable {v : Strip} {k i j x : Nat}

theorem actual (hk : k < v.period) (hi : i < v.period) :
    let r := rot v.period k i
    (layout v k).col r = cell v i ∧ (layout v k).pos r = direction v i ∧
    (layout v k).level r = liftHeight v k i := by
  have n := Nat.not_lt_of_ge (rot_bounds hk hi).1
  simp [layout,n,inverse_r hk hi]

theorem limits (hi : i < v.n) :
    i < v.period ∧ mirrorSlot v i < v.period ∧ i < mirrorSlot v i := by
  unfold mirrorSlot Strip.period
  omega

theorem pair_values (hk : k < v.period) (hi : i < v.n) :
    let o := layout v k
    let x := outSlot v k i
    let y := backSlot v k i
    x ≤ o.size ∧ y ≤ o.size ∧ o.col x = i+1 ∧ o.col y = i+1 ∧
      o.pos x = v.dir i ∧ o.pos y = (!v.dir i) ∧ rise o.level x y (-1) := by
  obtain ⟨oi,bi,lt⟩ := limits hi
  obtain ⟨vx,dx,lx⟩ := actual (v := v) hk oi
  obtain ⟨vy,dy,ly⟩ := actual (v := v) hk bi
  dsimp only [outSlot,backSlot]
  rw [whole_size,vx,vy,dx,dy]
  obtain ⟨cu,pu,hu⟩ := outbound hi
  obtain ⟨cb,pb,hb⟩ := inbound hi
  refine ⟨(rot_bounds hk oi).2,(rot_bounds hk bi).2,cu,cb,pu,pb,?_⟩
  unfold rise
  rw [lx,ly]
  unfold liftHeight
  rw [hu,hb]
  unfold rot
  (repeat' split) <;> omega

theorem poles (hk : k < v.period) (hi : i < v.n) :
    let o := layout v k
    let x := o.u (i+1)
    let y := o.v (i+1)
    x ≤ o.size ∧ y ≤ o.size ∧ o.col x = i+1 ∧ o.col y = i+1 ∧
      o.pos x = true ∧ o.pos y = false ∧ rise o.level x y (-1) := by
  obtain ⟨u,vv,a,b,c,d,g⟩ := pair_values hk hi
  have hu : (layout v k).u (i+1) =
      if v.dir i then outSlot v k i else backSlot v k i := rfl
  have hv : (layout v k).v (i+1) =
      if v.dir i then backSlot v k i else outSlot v k i := rfl
  dsimp only
  rw [hu,hv]
  cases z : v.dir i
  · simp only [Bool.false_eq_true,if_false]
    exact ⟨vv,u,b,a,by rw [d,z]; rfl,by rw [c,z],g.2,g.1⟩
  · simp only [if_true]
    exact ⟨u,vv,a,b,by rw [c,z],by rw [d,z]; rfl,g⟩

theorem at_slot (hk : k < v.period) (hi : i < v.n) (x : Nat)
    (hx : x = outSlot v k i ∨ x = backSlot v k i) :
    let o := layout v k
    o.col x ≤ o.n ∧ (o.pos x = true → x = o.u (o.col x)) ∧
      (o.pos x = false → x = o.v (o.col x)) := by
  obtain ⟨_,_,a,b,c,d,_⟩ := pair_values hk hi
  have hu : (layout v k).u (i+1) =
      if v.dir i then outSlot v k i else backSlot v k i := rfl
  have hv : (layout v k).v (i+1) =
      if v.dir i then backSlot v k i else outSlot v k i := rfl
  have u : i+1 ≤ (layout v k).n := hi
  dsimp only
  rcases hx with rfl|rfl <;> cases z : v.dir i <;> simp [a,b,c,d,hu,hv,u,z]

theorem every_slot (hk : k < v.period) (mx : x ≤ (layout v k).size) :
    let o := layout v k
    o.col x ≤ o.n ∧ (o.pos x = true → x = o.u (o.col x)) ∧
      (o.pos x = false → x = o.v (o.col x)) := by
  rw [whole_size] at mx
  by_cases l : 2 ≤ x
  · let t := readAt v.period k x
    have ht : t < v.period := at_bounds hk l mx
    have rev : rot v.period k t = x := inverse_l hk l mx
    by_cases h : t < v.n
    · exact at_slot hk h x (.inl rev.symm)
    have b : mirrorSlot v t < v.n := by
      unfold mirrorSlot Strip.period at *; omega
    have eq : mirrorSlot v (mirrorSlot v t) = t := by unfold mirrorSlot; omega
    refine at_slot hk b x (.inr ?_)
    rw [backSlot,eq,rev]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> simp [layout]

theorem noncross (hk : k < v.period) (hi : i < v.n) (hj : j < v.n) (ne : i ≠ j) :
    let o := layout v k
    Apart (o.u (i+1)) (o.v (i+1)) (o.u (j+1)) (o.v (j+1)) := by
  have t : Apart (outSlot v k i) (backSlot v k i) (outSlot v k j) (backSlot v k j) :=
    outside_pair v.n hk hi hj ne
  have hu (i) : (layout v k).u (i+1) =
      if v.dir i then outSlot v k i else backSlot v k i := rfl
  have hv (i) : (layout v k).v (i+1) =
      if v.dir i then backSlot v k i else outSlot v k i := rfl
  dsimp only
  rw [hu,hv,hu,hv]
  unfold Apart inside at *
  (repeat' split) <;> omega

theorem slots (hk : k < v.period) : Slots (layout v k) := by
  constructor
  · exact ⟨rfl,rfl⟩
  · intro x mx; exact (every_slot hk mx).1
  · rintro (_|i) h
    · rw [show (layout v k).u 0 = 0 by rfl]
      exact ⟨Nat.zero_le _,rfl,rfl⟩
    obtain ⟨u,_,a,_,b,_,_⟩ := poles (v := v) hk (i := i) h
    exact ⟨u,a,b⟩
  · rintro (_|i) h
    · rw [show (layout v k).v 0 = 1 by rfl]
      exact ⟨by rw [whole_size]; omega,rfl,rfl⟩
    obtain ⟨_,u,_,a,_,b,_⟩ := poles (v := v) hk (i := i) h
    exact ⟨u,a,b⟩
  · intro x mx; exact (every_slot hk mx).2.1
  · intro x mx; exact (every_slot hk mx).2.2
  · intro a b ha hb ne
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl _ ha.1)
    | succ i =>
      cases b with
      | zero => exact False.elim (Nat.lt_irrefl _ hb.1)
      | succ j => exact noncross (v := v) hk (i := i) (j := j) ha.2 hb.2 (by omega)
  · rintro (_|i) hi
    · exact False.elim (Nat.lt_irrefl _ hi.1)
    exact (poles (v := v) hk (i := i) hi.2).2.2.2.2.2.2

theorem turns (a : Anchor v k) : Turns (layout v k) := by
  have hk := a.index
  have t : readAt v.period k 2 = k := by simpa using inverse_r hk hk
  constructor
  · intro i hi
    rw [whole_size] at hi
    by_cases l : 2 ≤ i
    · have l' : 2 ≤ i+1 := by omega
      simpa only [layout,if_neg (Nat.not_lt_of_ge l),if_neg (Nat.not_lt_of_ge l')]
        using rotated_step (v := v) hk l hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      simp [layout,t,riseOf,liftHeight] <;> omega
  · intro i hi
    rw [whole_size] at hi
    by_cases l : 2 ≤ i
    · have l' : 2 ≤ i+1 := by omega
      have m := turn a.pos (at_bounds hk l' hi)
      rw [prev_at hk l hi] at m
      simpa only [layout,if_neg (Nat.not_lt_of_ge l),if_neg (Nat.not_lt_of_ge l')] using m
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      simp [layout,t,a.starts]
  · rfl
  · rfl
  · rfl

end Morgan.Comb
