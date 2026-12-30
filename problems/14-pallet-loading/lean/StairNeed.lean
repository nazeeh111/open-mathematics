import StairMotion

/-! The stationary record fills the entire normalized height.
Indeed the horizontal count on each unmarked row is divisible by
d−1. The stationary contribution at a mark is never divisible by
d−1, while the moving contribution is constant. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

variable {d g q e m t i j : ℕ} {R : Fin m → Run} {r s : Run}

theorem Sharp.multiple (ok : Sharp d g q e R) (p : Parameters d g q e)
    (hi : i≤d) (hj : j<d) : d-1 ∣ profile d g R false (i*(d+1)+j) := by
  have eq := ok.full p hi hj
  let A := profile d g R false (i*(d+1)+j)
  let B := profile d g R true (i*(d+1)+j)
  have val : d*A+(d-1)*B=d*((d-1)*g) := eq
  have x : A+(d-1)*(A+B)=(d-1)*(d*g) := by
    linarith only [val,congrArg (fun z => z*A) p.toScale.step]
  refine ⟨d*g-(A+B),?_⟩
  rw [Nat.mul_sub_left_distrib,← x,Nat.add_sub_cancel]

private theorem misses (p : Parameters d g q e) : ¬d-1 ∣ fixedCols d g q e := by
  intro bad
  have last : d-1 ∣ fixedCols d g q e+e := by
    rw [fixedCols,Nat.sub_add_cancel p.space.le]
    exact dvd_mul_right _ _
  have bound := Nat.le_of_dvd p.pos ((Nat.dvd_add_right bad).mp last)
  have := p.smallStep
  omega

theorem Duo.spans (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) (a : Straight r d g (d+1) 0) (one : s.times=1)
    (f : Uniform d g R) :
    s.rows=d+2 ∧ (d-1) ∣ (r.slice d g 0).cols+fixedCols d g q e := by
  have hd := p.toScale.hd
  have large := p.large
  obtain ⟨_,every⟩ := u.constant ok p a one f
  have div : d-1 ∣ (r.slice d g 0).cols+fixedCols d g q e := by
    have middle := u.between ok p a one (show 0<d-1 by omega)
    rw [every 1 hd] at middle
    have yes := ok.multiple p (show 0+1≤d from hd) hd
    rwa [add_zero,middle] at yes
  have no : ¬d-1 ∣ (r.slice d g 0).cols := fun h => misses p ((Nat.dvd_add_right h).mp div)
  have cover (i j) (hi : i≤d) (hj : j<d) :
      (s.slice d g 0).low≤i*(d+1)+j ∧ i*(d+1)+j<(s.slice d g 0).high d := by
    by_contra bad
    have yes := ok.multiple p hi hj
    rw [u.at_row,a.along hi hj,every i hi,Run.single one,Band.load,if_neg bad,add_zero] at yes
    exact no yes
  have bottom := (cover 0 0 (Nat.zero_le d) hd).1
  rw [zero_mul,zero_add] at bottom
  have top := (cover d (d-1) le_rfl (by omega)).2
  rw [Band.high,show (s.slice d g 0).rows=s.rows from rfl] at top
  have z : 0≤s.last := by unfold Run.last; omega
  have endAt := (Run.inside u.right le_rfl z).2
  have shortSide : 0*long d g+s.rows*short d g≤board d g := by
    change (s.grid (long d g) 0).y+s.rows*AxisChange.size (long d g) (short d g) s.turned≤_ at endAt
    rw [u.second] at endAt
    simp [AxisChange.size] at endAt
    rw [zero_mul,zero_add]
    omega
  have high := p.toScale.right 0 s.rows shortSide
  rw [zero_mul,zero_add,Stairs.height] at high
  refine ⟨Nat.eq_of_mul_eq_mul_right hd ?_,div⟩
  have y : (d+2)*d=d*(d+1)+d := by ring
  rw [mul_comm d] at high
  omega

theorem Duo.value (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) (a : Straight r d g (d+1) 0) (one : s.times=1)
    (f : Uniform d g R) :
    (d+1)*(r.slice d g 0).cols=(d-1)*q+2*e := by
  have fixed := (u.spans ok p a one f).1
  have slope := (u.constant ok p a one f).1
  have cols := (u.cross ok p a one p.toScale.hd).2.2
  have x := (u.left.valid (show 0<r.times from u.left.pos)).2.1
  have y := (u.right.valid (show 0<s.times from u.right.pos)).2.1
  rw [cols] at y
  simp [Form.eval] at x y
  have total := u.twice
  rw [Sharp,check,decide_eq_true_eq] at ok
  rw [ok.2.2.2.2.1] at total
  simp [Run.twice,u.first,u.second,a.row,a.times,one,fixed,slope,← x,← y,Stairs.horizontal] at total
  apply Int.ofNat_inj.mp
  push_cast
  linarith only [total]

theorem Sharp.necessary (ok : Sharp d g q e R) (p : Parameters d g q e) (low : m≤4) :
    ∃ n, q=e+(d+1)*n := by
  obtain ⟨r,s,u,a,one⟩ := ok.stationary p low
  have f := ok.uniform p low
  have div := (u.spans ok p a one f).2
  have val := u.value ok p a one f
  have fit : e≤q := p.limit (ok.trace p)
  let C := (r.slice d g 0).cols
  have eq : (d+1)*C=(d-1)*q+2*e := val
  have ge : e≤C := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
    linarith only [eq,Nat.mul_le_mul_left (d-1) fit,congrArg (fun z => z*e) p.toScale.step]
  have full : d-1 ∣ fixedCols d g q e+e := by
    rw [fixedCols,Nat.sub_add_cancel p.space.le]
    exact dvd_mul_right _ _
  have rem : d-1 ∣ C-e := by
    apply (Nat.dvd_add_right full).mp
    rw [add_assoc,Nat.add_sub_of_le ge,add_comm]
    exact div
  obtain ⟨n,h⟩ := rem
  have value : C=e+(d-1)*n := by omega
  refine ⟨n,Nat.eq_of_mul_eq_mul_left (show 0<d-1 by have := p.large; omega) ?_⟩
  rw [value] at eq
  linarith only [eq,congrArg (fun z => z*e) p.toScale.step]

#print axioms Duo.spans
#print axioms Duo.value
#print axioms Sharp.necessary
end PalletLoading.Support.Sampling.Profile.Runs
