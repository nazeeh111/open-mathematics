import TwoBands

/-! Any invariant of crossings that is constant along visits and true off
the cut must have one value on all crossings, including at the top level. -/
namespace Ribbon

noncomputable section
open Classical Zone
namespace Cut
namespace Two
variable {t : Two} {b : Bool} {i j k x y z : Nat}


theorem rights (e : t.cross i) : ∃ b, ¬t.part b i ∧ t.part b (i+1) := by
  by_cases d : t.part false i
  · have a := t.apart _ (Nat.le_of_lt (lt e)) false d
    refine ⟨true,a,?_⟩
    exact Classical.byContradiction fun c => e.2.change (iff_of_false a c)
  exact ⟨false,d,Classical.byContradiction fun c => e.1.change (iff_of_false d c)⟩

theorem lefts (e : t.cross i) : ∃ b, t.part b i ∧ ¬t.part b (i+1) := by
  by_cases d : t.part false i
  · exact ⟨false,d,fun z => e.1.change (iff_of_true d z)⟩
  have a := (show t.part false (i+1) from Classical.byContradiction fun c =>
    e.1.change (iff_of_false d c))
  have f := t.apart _ (lt e) false a
  exact ⟨true,Classical.byContradiction fun c => e.2.change (iff_of_false c f),f⟩

theorem next_exit (e : t.cross i) (g : t.cross j) (l : i<j) :
    ∃ k, k≤j ∧ ∃ b, (t.zone b).visit i k := by
  obtain ⟨b,x,y⟩ := rights e
  have w : ∃ k, i<k ∧ k≤j ∧ ¬t.part b (k+1) := by
    by_cases a : t.part b j
    · exact ⟨j,l,by omega,fun d => (gate g b).change (iff_of_true a d)⟩
    have d : j≠i+1 := fun c => a (c.symm ▸ y)
    exact ⟨j-1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  obtain ⟨k,⟨p,z,u⟩,m⟩ := minNat w
  have := lt g
  refine ⟨k,z,b,p,show k<t.n by omega,x,u,?_⟩
  intro a v s
  by_cases d : a=i+1
  · rw [d];exact y
  apply Classical.byContradiction
  intro q
  have h := m (a-1) ⟨by omega,by omega,by rw [Nat.sub_add_cancel (by omega)];exact q⟩
  omega

theorem prev_exit (e : t.cross i) (g : t.cross j) (l : i<j) :
    ∃ k, i≤k ∧ ∃ b, (t.zone b).visit k j := by
  obtain ⟨b,x,y⟩ := lefts g
  have w : ∃ k, i≤k ∧ k<j ∧ ¬t.part b k := by
    by_cases a : t.part b i
    · have h : ¬t.part b (i+1) := fun z => (gate e b).change (iff_of_true a z)
      have d : j≠i+1 := fun c => h (c ▸ x)
      exact ⟨i+1,by omega,by omega,h⟩
    exact ⟨i,by omega,l,a⟩
  obtain ⟨k,⟨p,z,u⟩,m⟩ := maxBy (n:=j) (fun a => a) (fun _ t => Nat.le_of_lt t.2.1) w
  refine ⟨k,p,b,z,lt g,u,y,?_⟩
  intro a v s
  by_cases d : a=j
  · rw [d];exact x
  apply Classical.byContradiction
  intro q
  have h : a≤k := m a ⟨by omega,by omega,q⟩
  omega

theorem same_on_crossings {P : Nat → Prop}
    (off : ∀ i, ¬t.cross i → P i)
    (pass : ∀ b i j, (t.zone b).visit i j → (P i ↔ P j))
    (e : t.cross i) (g : t.cross j) : P i ↔ P j := by
  suffices d : ∀ i j, t.cross i → t.cross j → i<j → (P i ↔ P j) by
    by_cases z : i=j
    · rw [z]
    by_cases l : i<j
    · exact d _ _ e g l
    exact (d _ _ g e (by omega)).symm
  intro i j u v l
  generalize z : j-i=k
  induction k using Nat.strongRecOn generalizing i j with
  | ind k ih =>
    obtain ⟨a,a1,b,w⟩ := next_exit u v l
    have t1 := w.lt
    rw [pass _ _ _ w]
    by_cases h : a=j
    · rw [h]
    by_cases c : t.cross a
    · exact ih (j-a) (by omega) a j c v (by omega) rfl
    obtain ⟨d,d1,r,q⟩ := prev_exit u v l
    have t2 := q.lt
    by_cases s : d=i
    · subst d
      exact (pass _ _ _ w).symm.trans (pass _ _ _ q)
    by_cases y : t.cross d
    · exact (pass _ _ _ w).symm.trans
        ((ih (d-i) (by omega) i d u y (by omega) rfl).trans (pass _ _ _ q))
    exact iff_of_true (off _ c) ((pass _ _ _ q).mp (off _ y))

theorem off (t : Two) (d : ¬t.cross i) : t.possible (t.D i) := by
  apply (Potential.zero ..).congr
  intro j _
  unfold D;rw [eq_comm,no];exact fun z => d z.1

theorem pass (a : t.clearOutside) (v : (t.zone b).visit i j) :
    t.possible (t.D i) ↔ t.possible (t.D j) := by
  have s := from_visit a v
  constructor
  · intro h
    exact (h.add s).congr (by intro z _; simp [← Bool.xor_assoc])
  intro h
  exact (s.add h).congr (by intro z _; simp [Bool.xor_assoc])

theorem terminal (u : t.cross i) : ∃ j, t.cross j ∧ t.possible (t.D j) := by
  obtain ⟨j,v,m⟩ := minBy (P:=t.cross) (t.zone false).extent ⟨i,u⟩
  refine ⟨j,v,(Potential.zero ..).congr ?_⟩
  intro k h
  unfold D
  rw [eq_comm,no]
  rintro ⟨_,d|d⟩
  · subst k
    obtain ⟨x,_,p,_⟩ := h.2
    have z := p.edge v.1
    exact Nat.not_lt_of_le (m x (desc v z).1) z.size
  exact Nat.not_lt_of_le (m k h.1) d.size

theorem every (a : t.clearOutside) (i : Nat) : t.possible (t.D i) := by
  by_cases h : t.cross i
  · obtain ⟨j,v,m⟩ := terminal h
    exact (same_on_crossings (t:=t) (P:=fun i => t.possible (t.D i)) (fun _ => off t) (fun _ _ _ q => pass a q) h v).mpr m
  exact off t h

#print axioms every

end Two
end Cut
end

end Ribbon
