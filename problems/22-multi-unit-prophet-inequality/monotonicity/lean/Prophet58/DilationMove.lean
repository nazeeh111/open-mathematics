import Prophet58.DilationShape

/-! The comparison of displacements, with all endpoints included. -/
namespace Prophet58.Dilation
noncomputable section
open Real Set
set_option maxHeartbeats 1200000

def advance (u x : ℝ) := u+(1-u)*x

variable {u x : ℝ}

theorem advance_pos (h : u ∈ Ioc (0:ℝ) 1) (p : 0 < x) : 0 < advance u x :=
  add_pos_of_pos_of_nonneg h.1 (mul_nonneg (sub_nonneg.mpr h.2) p.le)

theorem advance_mem (h : u ∈ Icc (0:ℝ) 1) (p : x ∈ Icc (0:ℝ) 1) :
    advance u x ∈ Icc (0:ℝ) 1 := by
  refine ⟨add_nonneg h.1 (mul_nonneg (sub_nonneg.mpr h.2) p.1),?_⟩
  unfold advance
  linarith only [mul_le_mul_of_nonneg_left p.2 (sub_nonneg.mpr h.2)]

theorem advance_deriv (u x : ℝ) : HasDerivAt (advance u) (1-u) x := by
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (1-u)).const_add u)

theorem scaled (h : u ∈ Icc (0:ℝ) 1) (p : x ∈ Icc (0:ℝ) 1) :
    psi u * psi x ≤ psi (advance u x) := by
  rcases h.1.eq_or_lt with e|e
  · simp [← e,psi,advance]
  have i : u ∈ Ioc (0:ℝ) 1 := ⟨e,h.2⟩
  let f := fun t => psi (advance u t)-psi u*psi t
  let d := fun t => (1-u)*log (advance u t)-psi u*log t
  let r := fun t => (1-u)^2 / advance u t - psi u/t
  have c : Continuous f :=
    (psi_continuous.comp (show Continuous (advance u) by unfold advance;fun_prop)).sub
      (continuous_const.mul psi_continuous)
  have df (t : ℝ) (ht : 0 < t) : HasDerivAt f (d t) t := by
    have z := advance_deriv u t
    have a := (psi_deriv (advance_pos i ht)).comp t z
    convert a.sub ((psi_deriv ht).const_mul (psi u)) using 1
    unfold d
    ring
  have dd (t : ℝ) (ht : 0 < t) : HasDerivAt d (r t) t := by
    have z := (advance_deriv u t).log (advance_pos i ht).ne'
    convert (z.const_mul (1-u)).sub ((hasDerivAt_log ht.ne').const_mul (psi u)) using 1
    unfold r
    simp only [div_eq_mul_inv]
    ring
  have s (a b : ℝ) (ha : 0 < a) (hb : a < b) (l : 0 < r a) : 0 ≤ r b := by
    have v := ha.trans hb
    change 0 < (1-u)^2 / advance u a - psi u/a at l
    change 0 ≤ (1-u)^2 / advance u b - psi u/b
    rw [sub_pos, div_lt_div_iff₀ ha (advance_pos i ha)] at l
    rw [sub_nonneg, div_le_div_iff₀ v (advance_pos i v)]
    unfold advance at l ⊢
    apply le_of_mul_le_mul_right _ ha
    linarith only [mul_lt_mul_of_pos_right l v,
      mul_le_mul_of_nonneg_left hb.le (mul_nonneg (psi_nonneg e) e.le)]
  have one : advance u 1 = 1 := by unfold advance;ring
  exact sub_nonneg.mp (single_turn c df dd
    (by simp [f,advance,psi]) (by simp [f,one,psi]) (by simp [d,one]) s p)

end
end Prophet58.Dilation
