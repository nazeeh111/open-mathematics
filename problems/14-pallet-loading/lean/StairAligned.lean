import StairDuo

/-! A long vertical record has only d units of slack in the
normalized board. Rising at the first mark forces all of this
slack below the record. Falling after the last mark forces all
of it above the record. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

variable {d g q e m s i j : ℕ} {R : Fin m → Run} {r u : Run}

theorem Run.Good.endAt (h : r.Good d g) (p : Scale d g) (z : r.rows=1)
    (hi : i<r.times) :
    (r.slice d g i).low+(if r.turned then d+1 else d)≤Stairs.height d := by
  have f := r.valid ⟨i,hi⟩
  have fit := (Run.inside h f.1 f.2).2
  let G := r.grid (long d g) i
  have eq : G.y+AxisChange.size (long d g) (short d g) r.turned≤board d g := by
    change G.y+r.rows*AxisChange.size (long d g) (short d g) r.turned≤board d g at fit
    rwa [z,one_mul] at fit
  exact (AxisChange.step (c:=d+1) (d:=d) (Scale.hb _ _) (Scale.ha _ _) r.turned eq).trans
    (AxisChange.within p.right le_rfl)

theorem Run.Good.lower (h : r.Good d g) (hi : i<r.times) :
    i*(d+1)≤(r.slice d g i).low := by
  have x := h.gap (Nat.zero_le i) hi
  rw [Nat.sub_zero] at x
  omega

theorem Run.Good.upper (h : r.Good d g) (p : Scale d g) (z : r.rows=1)
    (hi : i<r.times) :
    (r.slice d g i).low+(r.times-1)*(d+1)+(if r.turned then d+1 else d)≤
      Stairs.height d+i*(d+1) := by
  let j := r.times-1
  have hj : j<r.times := by unfold j; omega
  have gap := h.gap (show i≤j by unfold j; omega) hj
  have eq := congrArg (fun k => k*(d+1)) (Nat.sub_add_cancel (show i≤j by unfold j; omega))
  change (r.slice d g i).low+j*(d+1)+(if r.turned then d+1 else d)≤_
  linarith only [gap,eq,h.endAt p z hj]

structure Straight (r : Run) (d g n o : ℕ) : Prop where
  good : r.Good d g
  times : r.times=n
  row : r.rows=1
  low : ∀ i<n, (r.slice d g i).low=i*(d+1)+o

variable {n o : ℕ}

theorem Straight.hit (z : Straight r d g n o) (hi : i<n) (hj : j<s) (size : s≤d+1) :
    r.light d g s (i*(d+1)+o+j)=(r.slice d g i).cols := by
  exact z.good.hit z.row size (by rw [z.times]; exact hi)
    (by rw [z.low i hi]; omega) (by rw [z.low i hi]; omega)

theorem Run.Good.aligned (h : r.Good d g) (p : Scale d g) (t : r.turned=false)
    (count : r.times=d+1) : Straight r d g (d+1) 0 := by
  have z := h.rows p (by have := p.large; omega)
  refine ⟨h,count,z,?_⟩
  intro i hi
  rw [← count] at hi
  have a := h.lower hi
  have b := h.upper p z hi
  rw [count,Nat.add_sub_cancel,t,if_neg Bool.false_ne_true,
    show Stairs.height d=d*(d+1)+d by unfold Stairs.height; ring] at b
  omega

theorem Run.Good.window (h : r.Good d g) (p : Scale d g) (t : r.turned=true)
    (count : r.times=d) (hi : i<r.times) : (r.slice d g i).low≤i*(d+1)+d := by
  have z := h.rows p (by have := p.large; omega)
  have b := h.upper p z hi
  rw [count,t,if_pos rfl,add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one (d-1),Nat.sub_add_cancel p.hd,
    show Stairs.height d=d*(d+1)+d by unfold Stairs.height; ring] at b
  omega

theorem Run.Good.late (h : r.Good d g) (p : Scale d g) (t : r.turned=true)
    (count : r.times=d)
    (rise : r.light d g (d+1) (d-1)<r.light d g (d+1) d) : Straight r d g d d := by
  have z := h.rows p (by have := p.large; omega)
  have eq := Nat.sub_add_cancel p.hd
  obtain ⟨i,hi,start⟩ := Run.rises
    (show r.light d g (d+1) (d-1)<r.light d g (d+1) (d-1+1) by rwa [eq])
  rw [eq] at start
  have zero : i=0 := by
    by_contra bad
    have := Nat.le_mul_of_pos_left (d+1) (Nat.pos_of_ne_zero bad)
    have := h.lower hi
    omega
  subst i
  refine ⟨h,count,z,?_⟩
  intro j hj
  rw [← count] at hj
  have low := h.gap (Nat.zero_le j) hj
  rw [Nat.sub_zero,start] at low
  have := h.window p t count hj
  omega

theorem Run.Good.early (h : r.Good d g) (p : Scale d g) (t : r.turned=true)
    (count : r.times=d)
    (fall : r.light d g (d+1) (tick d (d-1)+1)<r.light d g (d+1) (tick d (d-1))) :
    Straight r d g d 0 := by
  have z := h.rows p (by have := p.large; omega)
  obtain ⟨i,hi,stop⟩ := Run.falls fall
  rw [Run.one z,tick_value] at stop
  have edge : i=d-1 := by
    have upper := h.window p t count hi
    have sub : d-1≤i := by
      apply le_of_not_gt
      intro bad
      have x := Nat.mul_le_mul_right (d+1) bad
      rw [Nat.succ_mul] at x
      omega
    omega
  subst i
  refine ⟨h,count,z,?_⟩
  intro j hj
  have low := h.lower (show j<r.times by omega)
  have high := h.gap (show j≤d-1 by omega) hi
  have eq := congrArg (fun k => k*(d+1)) (Nat.sub_add_cancel (show j≤d-1 by omega))
  dsimp only at eq
  rw [add_mul] at eq
  omega

#print axioms Run.Good.aligned
#print axioms Run.Good.late
#print axioms Run.Good.early
end PalletLoading.Support.Sampling.Profile.Runs
