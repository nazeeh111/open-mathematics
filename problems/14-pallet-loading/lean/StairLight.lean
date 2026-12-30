import StairNumbers

/-! Occupancy of a single record after changing the height units.
Occurrence indices need only be compared with their neighbors. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

namespace Run
variable {d g q e m s t i j : ℕ} {R : Fin m → Run} {r : Run}

def slice (r : Run) (d g i : ℕ) :=
  Stairs.band (short d g) (long d g) d (r.grid (long d g) i)

def light (r : Run) (d g s t : ℕ) :=
  ∑ i : Fin r.times, (r.slice d g i.val).load s t

def Good (r : Run) (d g : ℕ) :=
  r.check (Stairs.width d g) (board d g) (short d g) (long d g)=true

theorem Good.pos (h : r.Good d g) : 0<r.times := (form h).1

theorem Good.valid (h : r.Good d g) (hi : i<r.times) :
    ((r.grid (long d g) i).y:ℤ)=(r.bottom (long d g)).eval i ∧
    ((r.slice d g i).cols:ℤ)=r.cols.eval i ∧ 0<(r.slice d g i).cols := by
  have f := r.valid ⟨i,hi⟩
  have t := to_integer h f.1 f.2
  have e : ((r.slice d g i).cols:ℤ)=r.cols.eval i := t.2.2.1
  refine ⟨t.2.1,e,?_⟩
  have g' : 1≤r.cols.eval i := (bounds_at h f.1 f.2).2.2.1
  omega

theorem Good.gap (h : r.Good d g) (hi : i≤j) (hj : j<r.times) :
    (r.slice d g i).low+(j-i)*(d+1)≤(r.slice d g j).low := by
  have y := (h.valid (hi.trans_lt hj)).1
  have z := (h.valid hj).1
  have eq : (r.grid (long d g) i).y+((j-i)*long d g+0*short d g)≤
      (r.grid (long d g) j).y := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_add]
    rw [y,z]
    simp [Run.bottom,Form.eval,Nat.cast_sub hi]
    linarith
  simpa [slice,Stairs.band] using (AxisChange.extend (c:=d+1) (d:=d) (Scale.hb _ _)
    (Scale.ha _ _) eq)

theorem Good.next (h : r.Good d g) (hi : i<j) (hj : j<r.times) :
    (r.slice d g i).low+(d+1)≤(r.slice d g j).low := by
  have := h.gap hi.le hj
  have := Nat.le_mul_of_pos_left (d+1) (Nat.sub_pos_of_lt hi)
  omega

theorem Good.rows (h : r.Good d g) (a : Scale d g) (many : 1<r.times) : r.rows=1 := by
  obtain ⟨_,pos,e|small⟩ := form h
  · omega
  have ab : long d g<2*short d g := by
    have g₁ := a.positive
    have g₂ := Nat.mul_le_mul_right g (show 2≤d-1 by have := a.large; omega)
    have eq := a.shift
    unfold short at *
    omega
  have le : short d g≤AxisChange.size (long d g) (short d g) r.turned := by
    have := a.shift
    cases r.turned <;> simp [AxisChange.size]
    omega
  have b : r.rows*AxisChange.size (long d g) (short d g) r.turned≤long d g := by
    unfold high at small
    exact_mod_cast small
  by_contra bad
  have := Nat.mul_le_mul (show 2≤r.rows by omega) le
  omega

theorem present (h : 0<r.light d g s t) :
    ∃ i<r.times, (r.slice d g i).low≤t ∧ t<(r.slice d g i).high s := by
  apply Classical.byContradiction
  intro bad
  apply h.ne'
  exact sum_eq_zero fun i _ => if_neg (fun e => bad ⟨i,i.isLt,e⟩)

theorem rises (h : r.light d g s t<r.light d g s (t+1)) :
    ∃ i<r.times, (r.slice d g i).low=t+1 := by
  apply Classical.byContradiction
  intro bad
  apply not_le_of_gt h
  refine sum_le_sum fun i _ => ?_
  have ne : (r.slice d g i.val).low≠t+1 := fun e => bad ⟨i,i.isLt,e⟩
  unfold Band.load
  split_ifs <;> omega

theorem falls (h : r.light d g s (t+1)<r.light d g s t) :
    ∃ i<r.times, (r.slice d g i).high s=t+1 := by
  apply Classical.byContradiction
  intro bad
  apply not_le_of_gt h
  refine sum_le_sum fun i _ => ?_
  have ne : (r.slice d g i.val).high s≠t+1 := fun e => bad ⟨i,i.isLt,e⟩
  unfold Band.load
  split_ifs <;> omega

theorem one (z : r.rows=1) (i : ℕ) :
    (r.slice d g i).high s=(r.slice d g i).low+s := by
  rw [Band.high,show (r.slice d g i).rows=1 from z,one_mul]

theorem Good.hit (h : r.Good d g) (z : r.rows=1) (sm : s≤d+1)
    (hi : i<r.times) (lo : (r.slice d g i).low≤t) (up : t<(r.slice d g i).low+s) :
    r.light d g s t=(r.slice d g i).cols := by
  rw [light,sum_eq_single (⟨i,hi⟩ : Fin r.times)]
  · exact if_pos ⟨lo,by rw [one z]; exact up⟩
  · intro j _ ne
    have diff : j.val≠i := fun e => ne (Fin.ext e)
    apply if_neg
    rw [one z]
    rcases lt_or_gt_of_ne diff with lt|gt
    · have := h.next lt hi
      omega
    · have := h.next gt j.isLt
      omega
  · simp

theorem Good.miss (h : r.Good d g) (z : r.rows=1) (hi : i<r.times) :
    r.light d g d ((r.slice d g i).low+d)=0 := by
  apply sum_eq_zero
  intro j _
  apply if_neg
  rw [one z]
  rcases lt_trichotomy j.val i with lt|eq|gt
  · have := h.next lt hi
    omega
  · rw [eq]
    omega
  · have := h.next gt j.isLt
    omega

#print axioms Good.gap
#print axioms Good.hit
#print axioms Good.miss
end Run
end PalletLoading.Support.Sampling.Profile.Runs
