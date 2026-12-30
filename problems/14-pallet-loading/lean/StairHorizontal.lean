import StairIntervals

/-! Two repeated horizontal records cannot realize the first two
flat intervals and the dip between them. One record must therefore
be a singleton. The other must have all d+1 occurrences. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Projection

variable {d g q e m t : ℕ} {R : Fin m → Run} {r s : Run}

theorem Duo.at_row (v : Duo d g R false r s) (y : ℕ) :
    profile d g R false y=r.light d g d y+s.light d g d y := v.light y

theorem Sharp.near (ok : Sharp d g q e R) (p : Parameters d g q e) :
    0<profile d g R false d ∧ profile d g R false d<profile d g R false (d-1) ∧
      profile d g R false d<profile d g R false (d+1) := by
  have changes := p.threshold.changes (ok.trace p)
  have l := changes.lower 0 p.toScale.hd
  have z := changes.upper 0 p.toScale.hd
  rw [show tick d 0=d by simp [tick_value]] at l z
  exact ⟨changes.positive,l,z⟩

private theorem interval (h : r.Good d g) (one : r.rows=1) (hd : 0<d)
    (rise : r.light d g d t<r.light d g d (t+1)) :
    (∀ j<d, r.light d g d (t+1+j)=r.light d g d (t+1)) ∧
    r.light d g d (t+1+d)=0 := by
  obtain ⟨i,hi,atI⟩ := Run.rises rise
  refine ⟨?_,by rw [← atI]; exact h.miss one hi⟩
  intro j hj
  rw [← atI]
  exact (h.hit one (Nat.le_succ _) hi (Nat.le_add_right _ _) (by omega)).trans
    (h.hit one (Nat.le_succ _) hi le_rfl (by omega)).symm

private theorem impossible (u : Duo d g R false r s) (ok : Sharp d g q e R)
    (p : Parameters d g q e) (f : Uniform d g R)
    (ar : r.rows=1) (as' : s.rows=1)
    (fall : r.light d g d d<r.light d g d (d-1)) : False := by
  have hd := p.toScale.hd
  have large := p.large
  have sub := Nat.sub_add_cancel hd
  obtain ⟨i,hi,stop⟩ := Run.falls
    (show r.light d g d (d-1+1)<r.light d g d (d-1) by rwa [sub])
  rw [Run.one ar,sub] at stop
  have first : (r.slice d g i).low=0 := by omega
  have endA := u.left.miss ar hi
  rw [first,zero_add] at endA
  have equalA : r.light d g d (d-1)=r.light d g d 0 :=
    (u.left.hit ar (Nat.le_succ _) hi (by omega) (by omega)).trans
      (u.left.hit ar (Nat.le_succ _) hi (by omega) (by omega)).symm
  obtain ⟨on,_,up⟩ := ok.near p
  rw [u.at_row] at on
  rw [u.at_row,u.at_row] at up
  have startB : s.light d g d 0=0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨j,hj,x,_⟩ := Run.present h
    have l := u.right.miss as' hj
    rw [show (s.slice d g j).low=0 by omega,zero_add] at l
    omega
  have flat : profile d g R false (d-1)=profile d g R false 0 := by
    simpa using f.constant 0 (Nat.zero_le _) (d-1) (by omega)
  rw [u.at_row,u.at_row] at flat
  have shift := interval u.right as' hd
    (show s.light d g d (d-1)<s.light d g d (d-1+1) by rw [sub]; omega)
  rw [sub] at shift
  have firstB := shift.1 1 (by omega)
  have rise := interval u.left ar hd (show r.light d g d d<r.light d g d (d+1) by omega)
  have secondA := rise.1 (d-1) (by omega)
  have second : profile d g R false (d+1+(d-1))=profile d g R false (d+1) := by
    simpa using f.constant 1 hd (d-1) (by omega)
  rw [u.at_row,u.at_row] at second
  rw [show d+1+(d-1)=d+d by omega] at secondA second
  have endB := shift.2
  omega

theorem Sharp.stationary (ok : Sharp d g q e R) (p : Parameters d g q e) (low : m≤4) :
    ∃ r s, Duo d g R false r s ∧ Straight r d g (d+1) 0 ∧ s.times=1 := by
  obtain ⟨r,s,u⟩ := ok.duo p low false
  by_cases x : s.times=1
  · exact ⟨r,s,u,u.left.aligned p.toScale u.first (u.single ok p x),x⟩
  by_cases y : r.times=1
  · exact ⟨s,r,u.symm,u.right.aligned p.toScale u.second (u.symm.single ok p y),y⟩
  have oneR := u.left.rows p.toScale (by have := u.left.pos; omega)
  have oneS := u.right.rows p.toScale (by have := u.right.pos; omega)
  have fall := (ok.near p).2.1
  rw [u.at_row,u.at_row] at fall
  have f := ok.uniform p low
  exfalso
  rcases lt_or_ge (r.light d g d d) (r.light d g d (d-1)) with lt|ge
  · exact impossible u ok p f oneR oneS lt
  · exact impossible u.symm ok p f oneS oneR (by omega)

#print axioms Sharp.stationary
end PalletLoading.Support.Sampling.Profile.Runs
