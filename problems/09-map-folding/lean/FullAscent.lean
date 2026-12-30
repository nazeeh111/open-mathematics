import SurvivingPair

/-! The ascent on a full list. Two negative neighbors on the same page cannot be separated by turns alone. They must meet across the original end. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l : List Nat} {x p : Nat}

theorem turn_gap_parity (r : Road) (h : i ≤ j)
    (b : ∀ k, i ≤ k → k < j → ¬r.straight k) :
    r.dir i = r.dir j ↔ i%2=j%2 := by
  induction j with
  | zero =>
    rw [show i=0 by omega]
    simp
  | succ j ih =>
    by_cases f : i=j+1
    · rw [f]
      simp
    have u := ih (by omega) (fun k a e => b k a (by omega))
    have y : r.dir j ≠ r.dir (j+1) := b j (by omega) (by omega)
    cases x : r.dir i <;> cases z : r.dir j <;> cases w : r.dir (j+1) <;>
      simp [x,z,w] at u y ⊢ <;> omega

theorem AtCut.boundary (a : r.AtCut l i j) (c : r.Core)
    (s : ∀ k, k∈l → r.Branch k) (f : r.AllSteps l)
    (h : i%2=j%2) (z : r.dir i=r.dir j) :
    r.external i ∧ r.external (j+1) := by
  have b := s i a.first
  have d := s j a.last
  have v := b.within
  have u := d.within
  have ne := a.next.1
  by_cases e : j<i
  · have t : r.dir j = r.dir (j+1) := d.pulse
    have m := turn_gap_parity (i:=j+1) (j:=i) r e (by
      intro k q y g
      exact (a.next.2 k (f k ⟨by omega,g⟩)).1 e ⟨q,y⟩)
    have := m.mp (t.symm.trans z.symm)
    omega
  have h1 : i<j := by omega
  have a1 := (a.next.2 0 (f _ ⟨c.ends.1,c.first⟩)).2 h1
  have a2 := (a.next.2 (r.len-1) (f _ ⟨by omega,c.ends.2⟩)).2 h1
  exact ⟨.inl (by omega),.inr (by omega)⟩

theorem AtCut.left_encloser (a : r.AtCut l i j) (c : r.Core)
    (s : ∀ k, k∈l → r.Branch k) (f : r.AllSteps l)
    (t : r.Encloser l p i) : r.Incident l p := by
  have u := t.mate c s a.last a.next.1 a.pair
  cases b : r.dir i
  · cases e : r.dir j
    · have q := (a.boundary c s f u.1 (b.trans e.symm)).1.upper s
      exact t.carry c s f a.first (.inl rfl) (by simpa [b] using q)
    rw [u.2 e]
    exact ⟨a.last,.inr a.right⟩
  exact t.carry c s f a.first (.inl rfl) (by simpa [b] using a.left)

theorem AtCut.right_encloser (a : r.AtCut l i j) (c : r.Core)
    (s : ∀ k, k∈l → r.Branch k) (f : r.AllSteps l)
    (t : r.Encloser l p j) : r.Incident l p := by
  have u := t.mate c s a.first (Ne.symm a.next.1) a.pair.symm
  cases b : r.dir j
  · cases e : r.dir i
    · have q := (a.boundary c s f u.1.symm (e.trans b.symm)).2.upper s
      exact t.carry c s f a.last (.inr rfl) (by simpa [b] using q)
    rw [u.2 e]
    exact ⟨a.first,.inl a.left⟩
  exact t.carry c s f a.last (.inr rfl) (by simpa [b] using a.right)

/-- A blocked list has had
a step removed. The ascent argument is valid on the full path. -/
theorem BlockedList.proper (d : r.BlockedList x l) (c : r.Core)
    (m : 2 < l.length) : ∃ k, r.Branch k ∧ k ∉ l := by
  apply Classical.byContradiction
  intro b
  have f : r.AllSteps l := fun k h => Classical.byContradiction (fun e => b ⟨k,h,e⟩)
  have s := d.tour.steps
  obtain ⟨i,p,h,t,z⟩ := d.escape c m
  obtain ⟨j,a|a⟩ := d.around h
  · exact z (a.left_encloser c s f t)
  exact z (a.right_encloser c s f t)

#print axioms BlockedList.proper

end Morgan.Bank.Road
