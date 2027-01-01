import ShellTiles

/-!
The same hole can be left by at most five rectangular arrays, for every
choice of the shell profile. The side lengths may be given in binary.
Neither the flat list nor its coordinates require evaluating any shell
when the accumulated count below the hole is supplied directly.
-/

namespace PalletLoading.Shells
open Lines Grids Samples

variable {d q m L R E B T : ℕ}

/-- Two full-height side strips, two strips below and above the hole
inside the middle column, and the rest of the hole's row. -/
def five (d L R E B T : ℕ) : List Box :=
  [⟨0,0,L,B+d+T⟩, ⟨L+(1+E),0,R,B+d+T⟩,
   ⟨L,0,1+E,B⟩, ⟨L,B+d,1+E,T⟩, ⟨L+1,B,E,d⟩]

private theorem split_grid (hl : d+1 ∣ L) (hr : d+1 ∣ R)
    (he : d+1 ∣ E) (hc : d ∣ 1+E) (hh : d ∣ B+d+T)
    (hb : d+1 ∣ B) (ht : d+1 ∣ T) :
    Panel (L+(1+E)+R) (B+d+T) d (d+1)
      ⟨L,B,1,d⟩ (five d L R E B T) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Within]
    omega
  · intro p hp
    simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp only [Within] <;> omega
  · intro p hp
    simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨hl,hh⟩
    · exact Or.inr ⟨hr,hh⟩
    · exact Or.inl ⟨hc,hb⟩
    · exact Or.inl ⟨hc,ht⟩
    · exact Or.inr ⟨he,dvd_refl _⟩
  · intro p hp
    simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp only [Apart] <;> omega
  · simp [five,Apart]
    omega
  · simp only [five,Weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

def flat (d q m : ℕ) : List Box :=
  if q = 0 then [⟨0,0,d+1,d⟩]
  else five d ((q+1)*(d+1)) ((d-1)*(q-1)*(d+1))
      ((d-1)*(d+1)) (m*(d+1)) ((d*q-m)*(d+1))

theorem flat_count (d q m : ℕ) : (flat d q m).length ≤ 5 := by
  unfold flat
  split <;> simp [five]

theorem flat_panel (hd : 2 ≤ d) (hm : m ≤ d*q) :
    Panel (width d q) (height d q) d (d+1)
      ⟨(q+1)*(d+1),m*(d+1),1,d⟩ (flat d q m) := by
  by_cases z : q=0
  · subst q
    have : m=0 := by simpa using hm
    subst m
    simpa only [flat,if_true,grids,gap,levels] using
      (nested d hd (fun _ => 0) (fun _ => Nat.zero_le _) 0)
  · have w : (q+1)*(d+1)+(1+(d-1)*(d+1))+(d-1)*(q-1)*(d+1) = width d q := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
      rw [hi,hj,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
      unfold width
      ring
    have h : m*(d+1)+d+(d*q-m)*(d+1) = height d q := by
      rw [add_right_comm,← Nat.add_mul, Nat.add_sub_of_le hm]
      unfold height
      ring
    have c : 1+(d-1)*(d+1)=d*d := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
      rw [hi,Nat.add_sub_cancel_left]
      ring
    have p := split_grid (Nat.dvd_mul_left (d+1) (q+1))
      (Nat.dvd_mul_left (d+1) ((d-1)*(q-1)))
      (Nat.dvd_mul_left (d+1) (d-1))
      (by rw [c]; exact Nat.dvd_mul_right _ _)
      (B:=m*(d+1)) (T:=(d*q-m)*(d+1))
      (by rw [h]; exact Nat.dvd_mul_right _ _)
      (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    rw [w,h] at p
    rw [flat,if_neg z]
    exact p

theorem total (f : ℕ → ℕ) (hf : ∀ i, f i ≤ d) (q : ℕ) :
    levels f q ≤ d*q := by
  induction q with
  | zero => simp [levels]
  | succ q ih =>
    rw [levels,Nat.mul_succ]
    exact Nat.add_le_add ih (hf q)

/-- The gap box is literally identical in the two physical layouts. -/
theorem same_gap (hd : 2 ≤ d) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ d) (q : ℕ) :
    Panel (width d q) (height d q) d (d+1) (gap d f q) (grids d f q) ∧
    Panel (width d q) (height d q) d (d+1) (gap d f q) (flat d q (levels f q)) :=
  ⟨nested d hd f hf q,flat_panel hd (total f hf q)⟩

#print axioms flat_count
#print axioms flat_panel
#print axioms same_gap

end PalletLoading.Shells
