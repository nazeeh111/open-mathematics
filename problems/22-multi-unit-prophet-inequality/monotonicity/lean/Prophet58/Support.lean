import Prophet58.Contacts
import Prophet58.Information

/-!
Every nonempty threshold budget assigns positive probability to both
outcomes. A test table that decreases geometrically in the rejection
budget forces nonzero mass at a terminal state.
-/

namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory

theorem average_cell (D : Table) (P : Label) (j b : ℕ) :
    P.avg (cell D j b) = cell D j b P.rate := by
  cases b with
  | zero =>
    simp [cell,Label.avg]
  | succ b =>
    let s := prev D j (b+1)
    let r := D j b
    have h : Continuous (fun x => mix x s r) := by unfold mix; fun_prop
    change (∫ x, D j (b+1) - mix x s r ∂P.μ) = D j (b+1) - mix P.rate s r
    rw [integral_sub (integrable_const _) (P.finite h),integral_const,
      measureReal_univ_eq_one,one_smul]
    exact congrArg (fun u => D j (b+1)-u) (avg_mix P s r)

variable {k m : ℕ} {A : Maximizer k m} {B : Balanced A}
variable (R : Matched B)

theorem Matched.measure_cell (D : Table) (i : Index k (m+1)) :
    B.F i (cells D i.1 i.2) = B.F i 1 * cell D i.1 i.2 (R.P i).rate := by
  rw [R.reads i]
  exact congrArg _ (average_cell D (R.P i) _ _)

theorem Matched.floor_rate :
    ∃ c > (0:ℝ), ∀ i, 0 < B.F i 1 → c ≤ 1-(R.P i).rate := by
  let d := fun i => if B.F i 1 = 0 then (1:ℝ) else 1-(R.P i).rate
  have hd : ∀ i, 0 < d i := by
    intro i
    unfold d
    split
    · exact zero_lt_one
    · rename_i h
      exact sub_pos.mpr (R.live_rate i ((B.mass i).lt_of_ne (Ne.symm h))).2
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  refine ⟨_,(hd i).trans_eq h.symm,?_⟩
  intro j hj
  apply le_trans (Finset.inf'_le d (Finset.mem_univ j))
  simp [d,hj.ne']

include R in
theorem Matched.has_forced : ∃ i : Index k (m+1), i.2.val = 0 ∧ 0 < B.F i 1 := by
  obtain ⟨c,hc,low⟩ := R.floor_rate
  let D : Table := fun _ b => c^b
  by_contra! h
  have nn (i : Index k (m+1)) : B.F i (cells D i.1 i.2) ≤ 0 := by
    rw [R.measure_cell]
    rcases (B.mass i).eq_or_lt with hw|hw
    · rw [← hw,zero_mul]
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show i.2.val ≠ 0 from
      fun h0 => (not_le.mpr hw) (h i h0))
    rw [hb,cell]
    refine mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr ?_)
    have g : 0 ≤ prev D i.1 (b+1) := by
      cases i.1.val with
      | zero => rw [prev]
      | succ j => rw [prev]; exact pow_nonneg hc.le _
    refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (rate_range (R.P i)).1 g))
    change c^(b+1) ≤ (1-(R.P i).rate)*c^b
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (low i hw) (pow_nonneg hc.le b)
  have x := Finset.sum_nonpos (s := Finset.univ) (fun i _ => nn i)
  rw [B.root] at x
  exact (not_le.mpr (mul_pos A.fee_pos (pow_pos hc (m+1)))) x

include R in
theorem Matched.cap_strict : A.p < 1 := by
  obtain ⟨i,hi,hi'⟩ := R.has_forced
  have f := integral_mono_ae (integrable_const A.p)
    ((R.P i).finite (g := fun x => x) continuous_id) (R.terminal i hi)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at f
  exact f.trans_lt (R.live_rate i hi').2

theorem Matched.rate_pos (i : Index k (m+1)) : 0 < (R.P i).rate := by
  rcases (B.mass i).eq_or_lt with h|h
  · rw [R.empty i h.symm,point_rate]
    exact A.pos
  exact (R.live_rate i h).1

theorem Matched.rate_cap (i : Index k (m+1)) (hi : 0 < i.2.val) :
    (R.P i).rate ≤ A.p := by
  have t := integral_mono_ae ((R.P i).finite (g := fun x => x) continuous_id)
    (integrable_const A.p) (R.interior i hi)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at t
  exact t

end
end Prophet58.Threshold
