import StairHorizontal

/-! The stationary horizontal grid covers all marked rows. The
other record has constant width on interior intervals, so its
linear progression must have slope zero. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

variable {d g q e m t i : ℕ} {R : Fin m → Run} {r s : Run}

theorem Straight.mark (a : Straight r d g (d+1) 0) (hi : i<d) :
    r.light d g d (tick d i)=0 := by
  have miss := a.good.miss a.row (show i<r.times by rw [a.times]; omega)
  rwa [a.low _ (by omega),add_zero,← tick_value] at miss

theorem Straight.along (a : Straight r d g (d+1) 0) (hi : i≤d) (ht : t<d) :
    r.light d g d (i*(d+1)+t)=(r.slice d g i).cols := by
  simpa only [add_zero] using a.hit (Nat.lt_succ_of_le hi) ht (Nat.le_succ d)

theorem Run.single (one : s.times=1) (d g t : ℕ) :
    s.light d g d t=(s.slice d g 0).load d t := by
  unfold Run.light
  rw [one,Fin.sum_univ_one]
  rfl

theorem Duo.cross (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) (a : Straight r d g (d+1) 0) (one : s.times=1)
    (hi : i<d) : (s.slice d g 0).low≤tick d i ∧
      tick d i<(s.slice d g 0).high d ∧ (s.slice d g 0).cols=fixedCols d g q e := by
  have h := (ok.at_marks p hi).1
  rw [u.at_row,a.mark hi,zero_add,Run.single one,Band.load] at h
  split at h
  · rename_i b
    exact ⟨b.1,b.2,h⟩
  · have := p.nonempty
    omega

theorem Duo.between (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) (a : Straight r d g (d+1) 0) (one : s.times=1)
    (hi : i<d-1) :
    profile d g R false ((i+1)*(d+1))=(r.slice d g (i+1)).cols+fixedCols d g q e := by
  obtain ⟨x,_,z⟩ := u.cross ok p a one (show i<d by omega)
  have y := (u.cross ok p a one (show i+1<d by omega)).2.1
  have start := a.along (show i+1≤d by omega) p.toScale.hd
  rw [add_zero] at start
  rw [tick_value] at y
  have h := tick_add d i
  rw [u.at_row,start,Run.single one,Band.load,if_pos (by omega),z]

theorem Duo.constant (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) (a : Straight r d g (d+1) 0) (one : s.times=1)
    (f : Uniform d g R) :
    r.cols.slope=0 ∧ ∀ i≤d, (r.slice d g i).cols=(r.slice d g 0).cols := by
  have large := p.large
  have growth (j) (hj : j≤d) : ((r.slice d g j).cols:ℤ)=r.cols.c+(j:ℤ)*r.cols.slope :=
    (a.good.valid (show j<r.times by rw [a.times]; omega)).2.1
  have x := u.between ok p a one (show 0<d-1 by omega)
  have y := u.between ok p a one (show 1<d-1 by omega)
  rw [f.inside 1 (by omega)] at y
  rw [zero_add,one_mul] at x
  have eq := Nat.add_right_cancel (x.symm.trans y)
  have z := growth 1 (by omega)
  have w := growth 2 (by omega)
  change (r.slice d g 1).cols=(r.slice d g 2).cols at eq
  rw [eq] at z
  norm_num at z w
  have slope : r.cols.slope=0 := by omega
  refine ⟨slope,?_⟩
  intro j hj
  have l := growth j hj
  have b := growth 0 (Nat.zero_le d)
  rw [slope,mul_zero,add_zero] at l b
  exact_mod_cast l.trans b.symm

#print axioms Duo.cross
#print axioms Duo.constant
end PalletLoading.Support.Sampling.Profile.Runs
