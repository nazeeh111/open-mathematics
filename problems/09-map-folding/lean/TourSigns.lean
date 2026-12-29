import TourRotate

/-! A primitive return with a positive end forces a mixed pair. Only one integer measurement is left to check, even after rotating the list of steps. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {S : Nat → Prop} {x : Nat} {v : List Nat}

/-- A pair of inverse steps can never have two positive ends. -/
theorem Inverse.signs (f : r.Inverse S i j) (c : r.Core)
    (a : r.Branch i) (b : r.Branch j) (e : i ≠ j) (s : S i) (t : S j) :
    (r.dir i=false ∧ r.dir j=false) ∨ r.dir i ≠ r.dir j := by
  by_cases h : r.dir i = r.dir j
  · cases u : r.dir i
    · exact .inl ⟨rfl,h.symm.trans u⟩
    have q := c.active.opposite_changes a.within a.pulse u e (f i s)
    have z := c.active.opposite_changes b.within b.pulse (h.symm.trans u)
      (Ne.symm e) (f.symm j t)
    exact False.elim (no_self r i (q.1.trans z.1))
  exact .inr h

/-- The same-page and containment conclusions concern the original ranks.
No activity hypothesis on the intervening subpath is required. -/
theorem Inverse.alignment (f : r.Inverse S i j) (c : r.Core)
    (a : r.Branch i) (b : r.Branch j) (l : i<j) (s : S i) (t : S j)
    (v : r.dir i ≠ r.dir j) :
    i%2=j%2 ∧ r.read i (i+1)=r.read j (j+1) ∧
    ((r.dir i=true ∧ r.contains i (j+1)) ∨ (r.dir j=true ∧ r.contains (j+1) i)) := by
  cases p : r.dir i
  · have q : r.dir j=true := by cases t : r.dir j <;> simp [t,p] at v ⊢
    obtain ⟨d,e⟩ := c.active.opposite_changes b.within b.pulse q
      (by omega : j≠i) (f.symm j t)
    obtain ⟨g,z⟩ := c.good.reversed_arms b.within a.within b.pulse d e
    exact ⟨d.1.symm,(c.good.mixed_marks b.within a.within b.pulse a.pulse
      d.1 q p g z).symm,.inr ⟨q,z⟩⟩
  have q : r.dir j=false := by cases t : r.dir j <;> simp [t,p] at v ⊢
  obtain ⟨d,e⟩ := c.active.opposite_changes a.within a.pulse p
    (by omega : i≠j) (f i s)
  obtain ⟨g,z⟩ := c.good.reversed_arms a.within b.within a.pulse d e
  exact ⟨d.1,c.good.mixed_marks a.within b.within a.pulse b.pulse
    d.1 p q g z,.inl ⟨rfl,g⟩⟩

def middleCharge (r : Road) (i j : Nat) :=
  energy (marks (r.level (i+1)) (r.letters (i+1) (j-(i+1))))

theorem Inverse.measure (f : r.Inverse S i j) (c : r.Core)
    (a : r.Branch i) (b : r.Branch j) (l : i<j) (s : S i) (t : S j)
    (v : r.dir i ≠ r.dir j) (h : r.level j = r.level i+1) :
    r.read i (i+1)=r.read j (j+1) ∧
    (r.sectionAt i (j+1)).probes true = (r.sectionAt i (j+1)).probes false ∧
    r.middleCharge i j = 2*(r.sectionAt i (j+1)).probes false := by
  obtain ⟨p,u,z⟩ := f.alignment c a b l s t v
  have g := c.good.sectionAt (Nat.le_of_lt a.within) (show j+1≤r.len from b.within)
  have o : (r.sectionAt i (j+1)).len%2=1 := by rw [section_size]; omega
  have e : (r.dir (i+0)=true ∧ r.contains (i+0) (i+(j+1-i))) ∨
      (r.dir (i+(j+1-i))=true ∧ r.contains (i+(j+1-i)) (i+0)) := by
    rw [Nat.add_zero,Nat.add_sub_of_le (by omega : i≤j+1)]
    rw [← (show r.dir j = r.dir (j+1) from b.pulse)]
    exact z
  have w := g.mixed_effects o e
  rw [section_rise r (Nat.le_of_lt l) b.pulse,section_flow r l a.pulse v u] at w
  unfold middleCharge
  exact ⟨u,by omega,by omega⟩

def OrderedEnds (r : Road) (i j : Nat) :=
  r.UsableEnds (min i j) (max i j)

theorem OrderedEnds.flip (h : r.OrderedEnds i j) : r.OrderedEnds j i := by
  simpa only [OrderedEnds,Nat.min_comm j i,Nat.max_comm j i] using h

def measured (r : Road) (i j : Nat) :=
  (r.sectionAt (min i j) (max i j+1)).probes false

theorem Tour.pair_test (d : r.Tour x (i :: v ++ [j])) (c : r.Core)
    (f : r.IrreducibleReturn (retained (i :: v ++ [j])) (i :: v ++ [j])) :
    r.OrderedEnds i j ↔ (r.dir i = r.dir j ∨ r.measured i j = 0) := by
  obtain ⟨a,b,o,_⟩ := d.boundary
  have n : i ≠ j := by unfold afterCut at o; omega
  have e := f.pair.1
  have s : retained (i :: v ++ [j]) i := by simp [retained]
  have t : retained (i :: v ++ [j]) j := by simp [retained]
  rcases e.signs c a b n s t with ⟨l,g⟩|u
  · unfold OrderedEnds UsableEnds
    rcases Nat.le_total i j with h|h
    · simp [Nat.min_eq_left h,Nat.max_eq_right h,l,g]
    simp [Nat.min_eq_right h,Nat.max_eq_left h,l,g]
  rw [or_iff_right u]
  unfold OrderedEnds measured
  rcases d.rise c u with ⟨l,h⟩|⟨l,h⟩
  · rw [Nat.min_eq_left (Nat.le_of_lt l),Nat.max_eq_right (Nat.le_of_lt l)]
    obtain ⟨q,_,w⟩ := e.measure c a b l s t u h
    unfold middleCharge at w
    rw [UsableEnds,or_iff_right (fun z => u (z.1.trans z.2.symm)),and_iff_right q,
      and_iff_right h]
    omega
  rw [Nat.min_eq_right (Nat.le_of_lt l),Nat.max_eq_left (Nat.le_of_lt l)]
  obtain ⟨q,_,w⟩ := e.symm.measure c b a l t s (Ne.symm u) h
  unfold middleCharge at w
  rw [UsableEnds,or_iff_right (fun z => u (z.2.trans z.1.symm)),and_iff_right q,
    and_iff_right h]
  omega

#print axioms Inverse.measure
#print axioms Tour.pair_test
end Morgan.Bank.Road
