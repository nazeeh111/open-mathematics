import Compression

/-!
# The compressed Williams ranks form a permutation

All residues except zero are represented by i.succ for i : Fin n.
The rank at the deleted argument is b. All radii are odd, so
after subtracting the missing cut we can decode by division by two.
-/

namespace Balance.Fold
variable {n p b : ℕ}

lemma raw_odd (p : ℕ) (b x : ℤ) : ∃ j : ℤ, raw p b x = 2*j+1 := by
  unfold raw
  rcases r_signed (4*p) (arg b x) with he|he
  · obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp he
    refine ⟨2*x-b-1+2*p*z,?_⟩
    unfold arg at *
    linarith
  · obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp he
    refine ⟨-2*x+b-2*p*z,?_⟩
    unfold arg at *
    linarith

lemma raw_inj (b : ℤ) :
    Function.Injective (fun i : Fin p => raw p b i.val) := by
  intro i j he
  change radius (4*p) (arg b i.val) = radius (4*p) (arg b j.val) at he
  have hi := r_signed (4*p) (arg b i.val)
  have hj := r_signed (4*p) (arg b j.val)
  rw [he] at hi
  have hc : arg b i.val ≡ arg b j.val [ZMOD (4*(p:ℤ))] ∨
      arg b i.val ≡ -arg b j.val [ZMOD (4*(p:ℤ))] := by
    rcases hi with a|a <;> rcases hj with h|h
    · exact .inl (a.trans h.symm)
    · exact .inr (a.trans (by simpa only [neg_neg] using h.symm.neg))
    · exact .inr (a.trans h.symm.neg)
    · exact .inl (a.trans h.symm)
  rcases hc with h|h
  · obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
    have e : i.val ≡ j.val [MOD p] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨z,?_⟩
      unfold arg at hz
      linarith
    exact Fin.ext (e.eq_of_lt_of_lt i.isLt j.isLt)
  · obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
    unfold arg at hz
    rw [mul_assoc] at hz
    omega

lemma raw_at_zero (hb : 2*b ≤ n) : raw (n+1) b 0 = 2*(b:ℤ)+1 := by
  have he : arg b 0 ≡ 4*(↑(n+1:ℕ):ℤ) - (2*b+1) [ZMOD (4*↑(n+1:ℕ))] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨1,?_⟩
    unfold arg
    ring
  unfold raw
  rw [r_congr he]
  unfold radius
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma before_rank (hb : 2*b ≤ n) (i : Fin n) (hi : i.succ.val ≤ b) :
    raw (n+1) b i.succ.val < 2*(b:ℤ)+1 := by
  refine lt_of_le_of_ne ((raw_cut b (by omega) i.succ).1 hi) ?_
  intro e
  rw [← raw_at_zero hb] at e
  have hzero : i.succ = (0 : Fin (n+1)) := raw_inj _ e
  exact Fin.succ_ne_zero i hzero

lemma compressed_inj (hb : 2*b ≤ n) :
    Function.Injective (fun i : Fin n => compressed b i.succ) := by
  intro i j h
  have hi := before_rank hb i
  have hj := before_rank hb j
  have h₁ := (raw_cut b (by omega) i.succ).2
  have h₂ := (raw_cut b (by omega) j.succ).2
  have he : raw (n+1) b i.succ.val = raw (n+1) b j.succ.val := by
    change compressed b i.succ = compressed b j.succ at h
    unfold compressed inside at h
    split_ifs at h <;> omega
  have hij : i.succ = j.succ := raw_inj _ he
  exact Fin.ext (by have := congrArg Fin.val hij; simp at this; exact this)

def number (b : ℕ) (i : Fin n) : ℕ := (compressed b i.succ / 2).toNat

lemma number_spec (hb : 2*b ≤ n) (i : Fin n) :
    number b i < n ∧ 2*(number b i : ℤ)+1 = compressed b i.succ := by
  have hi := before_rank hb i
  have hj := (raw_cut b (by omega) i.succ).2
  have hr := r_range (by omega : (0:ℤ) < 4*↑(n+1:ℕ)) (arg b i.succ.val)
  change 0 ≤ raw (n+1) b i.succ.val ∧
    2*raw (n+1) b i.succ.val ≤ 4*↑(n+1:ℕ) at hr
  obtain ⟨v,hv⟩ := raw_odd (n+1) b i.succ.val
  unfold number compressed inside
  split_ifs <;> omega

noncomputable def ranks (hb : 2*b ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨number b i, (number_spec hb i).1⟩) (by
    apply Finite.injective_iff_bijective.mp
    intro i j h
    have he : number b i = number b j := congrArg Fin.val h
    apply compressed_inj hb
    change compressed b i.succ = compressed b j.succ
    rw [← (number_spec hb i).2, ← (number_spec hb j).2, he])

theorem ranks_spec (hb : 2*b ≤ n) (i : Fin n) :
    2*((ranks hb i).val : ℤ)+1 = compressed b i.succ :=
  (number_spec hb i).2

end Balance.Fold
