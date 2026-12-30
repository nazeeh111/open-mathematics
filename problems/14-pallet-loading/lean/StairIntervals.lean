import StairAligned

/-! The two vertical records occupy the two opposite alignments.
Their affine column counts force the same occupancy on every
unmarked interval except possibly the two outside intervals. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

variable {d g q e m : ℕ} {R : Fin m → Run} {r u : Run}

theorem Sharp.in_step (ok : Sharp d g q e R) (p : Parameters d g q e)
    (low : m≤4) :
    ∃ r u, Duo d g R true r u ∧ Straight r d g d 0 ∧ Straight u d g d d := by
  have changes := p.threshold.changes (ok.trace p)
  have rise : profile d g R true (d-1)<profile d g R true d := by
    simpa only [tick_value,zero_mul,zero_add] using changes.left 0 p.toScale.hd
  have fall : profile d g R true (tick d (d-1)+1)<profile d g R true (tick d (d-1)) :=
    changes.right _ (by have := p.large; omega)
  obtain ⟨r,u,v⟩ := ok.duo p low true
  obtain ⟨x,y⟩ := v.vertical ok p
  rw [v.light,v.light] at rise fall
  simp at rise fall
  have diff {z : Run} (a : Straight z d g d 0) (b : Straight z d g d d) : False := by
    have h := a.low 0 p.toScale.hd
    have k := b.low 0 p.toScale.hd
    have := p.large
    omega
  rcases lt_or_ge (r.light d g (d+1) (d-1)) (r.light d g (d+1) d) with lt|ge
  · have b := v.left.late p.toScale v.first x lt
    have f : u.light d g (d+1) (tick d (d-1)+1)<u.light d g (d+1) (tick d (d-1)) := by
      apply lt_of_not_ge
      intro h
      exact diff (v.left.early p.toScale v.first x (by omega)) b
    exact ⟨u,r,v.symm,v.right.early p.toScale v.second y f,b⟩
  · have b := v.right.late p.toScale v.second y (by omega)
    have f : r.light d g (d+1) (tick d (d-1)+1)<r.light d g (d+1) (tick d (d-1)) := by
      apply lt_of_not_ge
      intro h
      exact diff (v.right.early p.toScale v.second y (by omega)) b
    exact ⟨r,u,v,v.left.early p.toScale v.first x f,b⟩

structure Uniform (d g : ℕ) (R : Fin m → Run) : Prop where
  constant : ∀ i≤d, ∀ j<d, profile d g R false (i*(d+1)+j)=profile d g R false (i*(d+1))
  inside : ∀ i<d-1, profile d g R false ((i+1)*(d+1))=profile d g R false (d+1)

theorem Sharp.uniform (ok : Sharp d g q e R) (p : Parameters d g q e)
    (low : m≤4) : Uniform d g R := by
  obtain ⟨r,u,v,a,b⟩ := ok.in_step p low
  have hd := p.toScale.hd
  have first (j) (hj : j<d) : profile d g R true (0*(d+1)+j)=(r.slice d g 0).cols := by
    have zero : u.light d g (d+1) j=0 := by
      apply Finset.sum_eq_zero
      intro k _
      apply if_neg
      rw [b.low k (k.isLt.trans_eq b.times)]
      omega
    have val := a.hit hd (show j<d+1 by omega) le_rfl
    simpa [v.light,zero] using (show r.light d g (d+1) (0*(d+1)+0+j)=_ from val)
  have last (j) (hj : j<d) :
      profile d g R true (d*(d+1)+j)=(u.slice d g (d-1)).cols := by
    have zero : r.light d g (d+1) (d*(d+1)+j)=0 := by
      apply Finset.sum_eq_zero
      intro k _
      apply if_neg
      have hi := k.isLt.trans_eq a.times
      have l := Nat.mul_le_mul_right (d+1) hi
      rw [Nat.succ_mul] at l
      rw [Run.one a.row,a.low _ hi]
      omega
    have val := b.hit (show d-1<d by omega) (show j+1<d+1 by omega) le_rfl
    have t := congrArg (fun z => z*(d+1)) (Nat.sub_add_cancel hd)
    dsimp only at t
    rw [add_mul] at t
    change (d-1)*(d+1)+1*(d+1)=d*(d+1) at t
    rw [one_mul] at t
    rw [show (d-1)*(d+1)+d+(j+1)=d*(d+1)+j by omega] at val
    simpa [v.light,zero] using val
  have middle (i j) (hi : i<d-1) (hj : j<d) :
      profile d g R true ((i+1)*(d+1)+j)=(r.slice d g (i+1)).cols+(u.slice d g i).cols := by
    have l := a.hit (show i+1<d by omega) (show j<d+1 by omega) le_rfl
    have z := b.hit (show i<d by omega) (show j+1<d+1 by omega) le_rfl
    rw [show i*(d+1)+d+(j+1)=(i+1)*(d+1)+j by ring] at z
    rw [add_zero] at l
    rw [v.light]
    exact congrArg₂ Nat.add l z
  have mark (i) (hi : i<d) :
      (r.slice d g i).cols+(u.slice d g i).cols=Stairs.peak d q e := by
    have l := a.hit hi (Nat.lt_succ_self d) le_rfl
    have z := b.hit hi (Nat.succ_pos d) le_rfl
    rw [add_zero] at l z
    have h := (ok.at_marks p hi).2
    rw [tick_value,v.light] at h
    exact (congrArg₂ Nat.add l z).symm.trans h
  have mid (i j) (hi : i<d-1) (hj : j<d) :
      (profile d g R true ((i+1)*(d+1)+j):ℤ)=(Stairs.peak d q e:ℤ)+r.cols.slope := by
    rw [middle i j hi hj,Nat.cast_add]
    have h := congrArg (fun z : ℕ => (z:ℤ)) (mark i (by omega))
    dsimp only at h
    rw [Nat.cast_add,(a.good.valid (show i<r.times by rw [a.times]; omega)).2.1] at h
    rw [(a.good.valid (show i+1<r.times by rw [a.times]; omega)).2.1]
    simp only [Form.eval,Nat.cast_add,Nat.cast_one] at *
    linarith only [h]
  have flat (i j) (hi : i≤d) (hj : j<d) :
      profile d g R true (i*(d+1)+j)=profile d g R true (i*(d+1)+0) := by
    rcases eq_or_lt_of_le hi with eq|lt
    · subst i
      rw [last j hj,last 0 hd]
    cases i with
    | zero => rw [first j hj,first 0 hd]
    | succ i =>
      exact_mod_cast (mid i j (by omega) hj).trans (mid i 0 (by omega) hd).symm
  constructor
  · intro i hi j hj
    have x := ok.full p hi hj
    have y := ok.full p hi hd
    rw [flat i j hi hj] at x
    rw [add_zero] at x y
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel (x.trans y.symm))
  · intro i hi
    have z := (mid i 0 hi hd).trans (mid 0 0 (by have := p.large; omega) hd).symm
    have x := ok.full p (show i+1≤d by omega) hd
    have y := ok.full p (show 0+1≤d from hd) hd
    rw [Int.ofNat_inj] at z
    rw [z] at x
    simpa using Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel (x.trans y.symm))

#print axioms Sharp.in_step
#print axioms Sharp.uniform
end PalletLoading.Support.Sampling.Profile.Runs
