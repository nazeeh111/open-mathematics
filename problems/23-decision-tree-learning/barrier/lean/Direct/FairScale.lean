import Direct.FairTransfer

/-!
All inequalities in the growth argument are integral. The parameter A
means that the required advantage is at least 1/A. In particular A=3
means error at most one third. The height j in Lean is one less than
the level in the paper.
-/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Width Direct.Read
noncomputable section
namespace Direct.RowPair

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8000

theorem advantage (j k r N a A : ℕ) (hk : 0 < k) (hr : 0 < r)
    (T : DTree (Domain j k r)) (small : T.leaves ≤ 2^a)
    (few : 2*A*miss (target j k r N (fun _ => false)) T +
      Fintype.card (Input (Domain j k r)) ≤ A * Fintype.card (Input (Domain j k r))) :
    r*k*9^(j+1) ≤ A*a*2^(j+1) := by
  let U := Fintype.card (Input (Domain j k r))
  let E := miss (target j k r N (fun _ => false)) T
  have h : 2^(r*k*9^(j+1) * (U - 2*E)) ≤ (2^a)^ (U * 2^(j+1)) :=
    (expensive j k r N hk hr T).trans (Nat.pow_le_pow_left small _)
  rw [← pow_mul] at h
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  have le : 2*A*E + U ≤ A*U := few
  have s : U ≤ A * (U-2*E) := by
    rw [Nat.mul_sub]
    have c : A* (2*E) + U ≤ A*U := by linarith only [le]
    omega
  have u : 0 < U := Fintype.card_pos
  apply le_of_mul_le_mul_right _ u
  have m := Nat.mul_le_mul_left (r*k*9^(j+1)) s
  have t := Nat.mul_le_mul_left A b
  linarith only [t,m]

theorem choose_repeat {N w : ℕ} (hw : 0 < w) (room : 2^(5*w) ≤ N) :
    ∃ r, 0 < r ∧ 2^(5*r*w) ≤ N ∧ N < 2^(10*r*w) := by
  have e : ∃ d : ℕ, N < 2^(5*d*w) := by
    refine ⟨N+1,lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)⟩
    have y := Nat.mul_le_mul_left (5*(N+1)) hw
    omega
  let m := Nat.find e
  have top : N < 2^(5*m*w) := Nat.find_spec e
  have hm : 1 < m := by
    by_contra no
    have q := Nat.mul_le_mul_right w (show 5*m ≤ 5 by omega)
    exact (not_le_of_gt top) ((Nat.pow_le_pow_right (by decide : 0 < 2) q).trans room)
  refine ⟨m-1,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min e (show m-1 < m by omega))
  have q := Nat.mul_le_mul_right w (show 5*m ≤ 10*(m-1) by omega)
  exact lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide : 0 < 2) q)

/-- A weak Bernoulli estimate suffices to beat every fixed power. -/
theorem factor (p : ℕ) : (p+8)*8^p ≤ 8*9^p := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [pow_succ,pow_succ]
    linarith only [Nat.zero_le (p*8^p),ih]

theorem ratio {j A a : ℕ} (scale : 88*A*a ≤ j) :
    11*A*a * 8^(j+1) < 9^(j+1) := by
  have b := factor (j+1)
  have h := Nat.mul_lt_mul_of_pos_right
    (show 88*A*a < j+1+8 by omega) (show 0 < 8^(j+1) from pow_pos (by decide) _)
  linarith only [b,h]

theorem words_fit {j k r N : ℕ} (hk : 0 < k) (hr : 0 < r)
    (low : 2^(5*r*width j k) ≤ N) :
    2 * count j k ^ 3 ≤ N ∧ Fintype.card (Domain j k r) ≤ N := by
  have wp : 0 < width j k := Nat.mul_pos hk (pow_pos (by decide) _)
  have wle : width j k ≤ r*width j k := by
    simpa using Nat.mul_le_mul_right (width j k) hr
  constructor
  · unfold count
    rw [← pow_mul,← pow_succ']
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) low
    rw [mul_assoc 5]
    omega
  rw [dimensions]
  let u := r*width j k
  have t : k*r*12^(j+1) ≤ u*u := by
    have h : 12^(j+1) ≤ 4^(j+1)*4^(j+1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    have a := Nat.mul_le_mul_left (k*r) h
    have s : k*r ≤ k*r*(k*r) := by
      simpa using Nat.mul_le_mul_left (k*r) (Nat.mul_pos hk hr)
    have m := Nat.mul_le_mul_right (4^(j+1)*4^(j+1)) s
    unfold u width
    linarith only [a,m]
  have b : u*u < 2^u * 2^u :=
    Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self Nat.lt_two_pow_self.le
      (Nat.two_pow_pos _)
  rw [← pow_add] at b
  apply le_trans _ low
  rw [mul_assoc 5]
  have y := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show u+u ≤ 5*u by omega)
  change 1+k*r*12^(j+1) ≤ 2^(5*u)
  omega

theorem impossible {j k r N A a : ℕ} (hk : 0 < k) (hr : 0 < r)
    (scale : 88*A*a ≤ j) (high : N < 2^(10*r*width j k))
    (T : DTree (Domain j k r))
    (few : 2*A*miss (target j k r N (fun _ => false)) T +
      Fintype.card (Input (Domain j k r)) ≤ A * Fintype.card (Input (Domain j k r))) :
    (2*N)^a < T.leaves := by
  have h : 2*N ≤ 2^(11*r*width j k) := by
    have z := Nat.mul_le_mul_left 2 high.le
    rw [← pow_succ'] at z
    apply z.trans
    apply Nat.pow_le_pow_right (by decide)
    have p : 0 < r*width j k := Nat.mul_pos hr (Nat.mul_pos hk (pow_pos (by decide) _))
    linarith
  by_contra no
  have base := (le_of_not_gt no).trans (Nat.pow_le_pow_left h a)
  rw [← pow_mul] at base
  have b := advantage j k r N _ A hk hr T base few
  have gap := Nat.mul_lt_mul_of_pos_left (ratio scale) (Nat.mul_pos hr hk)
  rw [show (8 : ℕ) = 4*2 by decide, mul_pow] at gap
  unfold width at b
  linarith only [b,gap]

end Direct.RowPair
