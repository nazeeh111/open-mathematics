import SpanVisit

/-! A visit between leaf children which cannot be shortened needs
a nonzero coordinate at the other arm. If one arm already vanishes
on this interval, an ancestor of the parent must lie inside it. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y u : Nat}

def ClearRange (r : Road) (x i j : Nat) :=
  ∀ k, i≤k → k≤j → r.straight k → r.wind x k=0

def ClearAway (r : Road) (p x : Nat) :=
  ∀ i j, r.Tip i → r.Tip j → (p<i ∨ j<p) → r.ClearRange x i j

theorem LevelSpan.away (z : r.LevelSpan (r.wind x)) (p : Nat) (l : x≤r.len) :
    r.ClearAway p x :=
  fun _ _ s t _ _ a b w => z.zero l s t a b w

theorem ClearRange.transfer (z : r.ClearRange x i j) (c : r.Core)
    (d : r.Door p k x y) (f : r.dir k=false)
    (s : r.Tip i) (b : i≤j) (endBound : j<r.len) (o : p<i ∨ j<p) : r.ClearRange y i j := by
  intro u l v w
  have e := d.differences c u (by omega) w
    i s.within s.pulse
  have q := (d.foot.constant (c.good.child d.upper d.lower d.mark d.next.1.2)).trans f
  rw [pole_eq q,s.zero _ (d.foot.bound d.lower)] at e
  have a := d.start
  unfold limb at a
  simp only [pole,lowerWind,z u l v w,z i (Nat.le_refl _) b s.pulse] at e
  (repeat' split at e) <;> omega

theorem InsidePass.off (v : r.InsidePass p m i j) : p<i ∨ j<p := by
  have := v.into.diff
  have := v.out.diff
  have w : ¬(i<p ∧ p<j) := fun h => v.gap p h.1 h.2 (.inl rfl)
  omega

theorem InsidePass.no_clear (v : r.InsidePass p m i j) (d : r.Residual)
    (t : r.Twig p) (a : limb p m) (b : limb p x) (n : x≠m)
    (q : r.freePair i j) : ¬r.ClearRange x i j := by
  intro clear
  have c := d.toCore
  obtain ⟨w,h⟩ := v.other_side c t a b n
  obtain ⟨l,u⟩ := v.internal t c
  have li := Nat.lt_trans v.lt v.last
  have y1 := t.port c li v.into
  have y2 := t.port c v.last v.out
  have s := t.leaves i li v.into
  have r1 := t.leaves j v.last v.out
  have g : r.Door p i x i := ⟨t.within,li,t.pulse,y1.1,b,.inl rfl,w⟩
  have e : r.Door p j x (j+1) := ⟨t.within,v.last,t.pulse,y2.1,b,.inr rfl,h⟩
  have z : r.Cancelled i j := by
    intro k lo hi mark
    rw [balanced_iff,balanced_iff]
    exact ⟨clear.transfer c g y1.2 s (Nat.le_of_lt v.lt) v.last v.off _ lo hi mark,
      clear.transfer c e y2.2 s (Nat.le_of_lt v.lt) v.last v.off _ lo hi mark⟩
  exact d.missing (z.shorten (s.clips r1 c t.within t.pulse v.into v.out v.lt q)
    c l u s r1 d.shorter)

theorem stationary (r : Road) (a : limb p x) (b : limb p y) (q : k≠p)
    (h : ¬r.transit k p) : r.wind x k=r.wind y k := by
  have w : r.wind (p+1) k=r.wind p k := by
    rw [wind,wind,crossing,crossing,total_step,signal_off h,Int.add_zero]
    split <;> split <;> first | rfl | omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    first | exact w | exact w.symm | rfl

theorem InsidePass.ancestor (v : r.InsidePass p m i j) (d : r.Residual)
    (t : r.Twig p) (a : limb p m) (b : limb p x) (z : r.ClearAway p x)
    (q : r.freePair i j) :
    ∃ k, i<k ∧ k<j ∧ r.straight k ∧ r.dir k=true ∧ r.transit k p := by
  obtain ⟨y,h,e⟩ := a.mate
  have c := d.toCore
  have s := t.leaves i (Nat.lt_trans v.lt v.last) v.into
  have r1 := t.leaves j v.last v.out
  have clear := z i j s r1 v.off
  apply Classical.byContradiction
  intro no
  apply v.no_clear d t a h e q
  intro k l u w
  have := v.off
  have o := v.last
  have n : ¬r.transit k p := by
    intro f
    have l1 : i<k := by
      by_cases a1 : i=k
      · subst k;exact (s.none _ t.within f).elim
      omega
    have u1 : k<j := by
      by_cases a1 : k=j
      · subst k;exact (r1.none _ t.within f).elim
      omega
    cases y1 : r.dir k
    · obtain ⟨g,m1,d1,w1⟩ := c.good.first_branch t.within f
      obtain ⟨f0,f1,f2⟩ := c.inner_child s r1 l1 u1 w y1 m1 d1
      exact no ⟨g,f1,f2,c.good.child (by omega) m1 w d1.1.2,f0,w1.resolve_left (by omega)⟩
    exact no ⟨k,l1,u1,w,y1,f⟩
  exact (stationary r h b (by omega : k≠p) n).trans (clear k l u w)

#print axioms InsidePass.ancestor

end Morgan.Bank.Road
