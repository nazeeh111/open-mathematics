import ReturnWords

/-! A closed walk of the original cut vector gives a word that cancels under every restriction of the straight-step coordinates. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y : Nat}

theorem Core.move_group (c : r.Core) (l : i<r.len) (d : ¬r.EqualWind i (i+1)) :
    ∃ p, r.Branch p ∧ r.Member p i := by
  have s : r.straight i := Classical.byContradiction fun h => d (c.good.across_turn l h)
  cases u : r.dir i
  · by_cases f : ∃ k, r.Branch k ∧ r.transit k i
    · obtain ⟨k,b,t⟩ := f
      obtain ⟨p,m,v,e⟩ := c.good.parent b.within b.pulse t
      exact ⟨p,⟨m,v⟩,.inr ⟨e,u⟩⟩
    exfalso
    apply d
    intro k m w
    have a : ¬r.transit k i := fun v => f ⟨k,⟨m,w⟩,v⟩
    rw [wind,wind,crossing,crossing,total_step,signal_off a,Int.add_zero]
    by_cases h : k=i
    · subst k
      simp [u,(c.active _ l s).2]
    simp only [show k<i+1 ↔ k<i by omega]
  exact ⟨i,⟨l,s⟩,.inl ⟨rfl,u⟩⟩

/-- The next crossing takes the same edge in reverse. -/
theorem Core.return_edge (c : r.Core) (o : i<j) (b : j≤r.len)
    (e : r.EqualWind i j) (d : ¬r.EqualWind i (i+1)) :
    ∃ k, i<k ∧ k<j ∧ r.Branch k ∧ r.EqualWind (i+1) k ∧ r.EqualWind i (k+1) := by
  have l : i<r.len := by omega
  obtain ⟨p,s,v⟩ := c.move_group l d
  have ex : ∃ k, i<k ∧ k<j ∧ r.Member p k := by
    apply Classical.byContradiction
    intro no
    have h := s.fixed_group c o b (fun k a q t => no ⟨k,a,q,t⟩)
    exact v.move c s l (h.trans (e.group c s).symm)
  obtain ⟨k,⟨a,q,t⟩,f⟩ := pick_first (fun k => i<k ∧ k<j ∧ r.Member p k) ex
  have z := s.fixed_group c a (show k≤r.len by omega)
    (fun h w u m => f h u ⟨w,by omega,m⟩)
  have m : k<r.len := by omega
  obtain ⟨x,g,r1⟩ := v.arms t c s l m (x:=i+1) (.inr rfl)
  obtain ⟨y,h,r2⟩ := v.arms t c s l m (x:=i) (.inl rfl)
  rcases g with rfl|rfl
  · rcases h with rfl|rfl
    · exact (v.move c s l ((r1.group c s).trans (r2.group c s).symm)).elim
    exact ⟨_,a,q,⟨m,t.straight c s m⟩,r1,r2⟩
  exact (t.move c s m ((r1.group c s).symm.trans z)).elim

open Classical in
noncomputable def pulseList (r : Road) (x y : Nat) : List Nat :=
  (List.range' x (y-x)).filter (fun k => decide (r.straight k))

theorem pulseList.append (r : Road) (o : x≤i) (d : i≤y) :
    r.pulseList x y = r.pulseList x i ++ r.pulseList i y := by
  unfold pulseList
  conv => lhs; rw [show y-x=i-x+(y-i) by omega,← List.range'_append_1,
    Nat.add_sub_of_le o,List.filter_append]

open Classical in
theorem pulseList.head (r : Road) (d : i<j) :
    r.pulseList i j =
      if r.straight i then i :: r.pulseList (i+1) j else r.pulseList (i+1) j := by
  classical
  unfold pulseList
  conv => lhs; rw [show j-i=(j-(i+1))+1 by omega,List.range'_succ,List.filter_cons]
  simp

theorem Core.walk_cancel (c : r.Core) (o : i≤j) (u : j≤r.len)
    (e : r.EqualWind i j) : r.Retrace r.Branch (r.pulseList i j) := by
  generalize h : j-i=n
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    by_cases z : i=j
    · subst j
      rw [pulseList,Nat.sub_self,List.range'_zero,List.filter_nil]
      exact .nil
    have l : i<j := by omega
    rw [pulseList.head r l]
    by_cases y : r.EqualWind i (i+1)
    · have t := ih (j-(i+1)) (by omega) l u (y.symm.trans e) rfl
      split
      · have w : r.Quiet r.Branch i := by
          intro k b
          rw [increment,y k b.within b.pulse,Int.sub_self]
        exact Retrace.join (.still w) t
      exact t
    obtain ⟨k,a,b,w,v,f⟩ := c.return_edge l u e y
    have s : r.straight i := Classical.byContradiction
      fun t => y (c.good.across_turn (by omega) t)
    have r1 := ih (k-(i+1)) (by omega) a (Nat.le_of_lt w.within) v rfl
    have r2 := ih (j-(k+1)) (by omega) b u (f.symm.trans e) rfl
    have q : r.Inverse r.Branch i k := by
      intro h d
      rw [increment,increment,v h d.within d.pulse,f h d.within d.pulse,Int.neg_sub]
    rw [if_pos s,pulseList.append r a (Nat.le_of_lt b),pulseList.head r b,if_pos w.pulse]
    simpa using (r1.enclose q).join r2

theorem Core.retraces (c : r.Core) :
    r.Retrace r.Branch (r.pulseList 0 r.len) :=
  c.walk_cancel (Nat.zero_le _) (Nat.le_refl _) (fun _ l _ =>
    (wind_zero _ _).trans (wind_end l).symm)

#print axioms Core.retraces
end Morgan.Bank.Road
