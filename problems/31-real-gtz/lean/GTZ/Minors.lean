import GTZ.Spectral

/-! The minor test for a pair of complementary three-row blocks. -/
noncomputable section
open Matrix
namespace GTZ

/-- Sum of squared determinants of the nine single row exchanges. -/
def adjacent (A B : Mat) : ℝ :=
  ∑ i, ∑ j, (A.updateRow j (B i)).det ^ 2

theorem exchange_mul (A B C : Mat) (i j : Fin 3) :
    (A * C).updateRow j ((B * C) i) = A.updateRow j (B i) * C :=
  Matrix.ext fun k l =>
    if h : k = j then by simp [mul_apply, updateRow_apply, h]
    else by simp [mul_apply, updateRow_apply, h]

theorem adjacent_mul (A B C : Mat) :
    adjacent (A*C) (B*C) = C.det^2 * adjacent A B := by
  simp only [adjacent, exchange_mul, det_mul, mul_pow, Finset.mul_sum, mul_comm _ (C.det ^ 2)]

theorem adjacent_left (C : Mat) : adjacent 1 C = tr (Cᵀ * C) := by
  simp [adjacent, tr, mul_apply, Fin.sum_univ_three, det_fin_three, updateRow_apply, one_apply]
  ring

set_option maxHeartbeats 1000000 in
theorem adjacent_right (C : Mat) : adjacent C 1 = second (Cᵀ * C) := by
  simp [adjacent, second, mul_apply, Fin.sum_univ_three, det_fin_three, updateRow_apply, one_apply]
  ring

set_option maxHeartbeats 1600000 in
theorem cramer (A : Mat) (y : V) (k : Fin 3) :
    (∑ j, (A.updateRow j y).det * A j k) = A.det * y k := by
  fin_cases k
  all_goals simp [Fin.sum_univ_three, det_fin_three, updateRow_apply]
  all_goals ring

def chart (A B : Mat) : Mat :=
  Matrix.of fun i j => A.det⁻¹ * (A.updateRow j (B i)).det

theorem chart_mul (A B : Mat) (h : A.det ≠ 0) : chart A B * A = B :=
  Matrix.ext fun i k => by
    simp only [mul_apply, chart, of_apply, mul_assoc, ← Finset.mul_sum, cramer, inv_mul_cancel_left₀ h]

theorem neighboring (A B C : Mat) (h : C*A = B) :
    adjacent A B = A.det^2 * tr (Cᵀ * C) ∧
    adjacent B A = A.det^2 * second (Cᵀ * C) ∧
    B.det^2 = A.det^2 * (Cᵀ * C).det :=
  have ha := adjacent_mul 1 C A
  have hb := adjacent_mul C 1 A
  ⟨by simpa only [one_mul, h, adjacent_left] using ha,
   by simpa only [one_mul, h, adjacent_right] using hb,
   by simp only [← h, det_mul, det_transpose, mul_pow, ← sq, mul_comm (C.det ^ 2)]⟩

def score (A B : Mat) :=
  125 * A.det^2 - 25 * adjacent A B + 5 * adjacent B A - B.det^2

/-- A genuine all-directions test on an arbitrary split into two blocks.
It does not presume the indicated triple is a maximum-volume one. -/
theorem good_block (A B : Mat) (hq : 0 < A.det^2)
    (hd : 0 ≤ score A B)
    (ha : adjacent A B < 10 * A.det^2 ∨ adjacent B A < 25 * A.det^2) (x : V) :
    energy (B *ᵥ x) ≤ 5 * energy (A *ᵥ x) :=
  have h : A.det ≠ 0 := fun e => (by simp [e] at hq)
  have hc := chart_mul A B h
  have t := neighboring A B _ hc
  have g := score_bound _ hq t.1 t.2.1 t.2.2 hd ha (A *ᵥ x)
  by simpa only [mulVec_mulVec, hc] using g

theorem adjacent_nonneg (A B : Mat) : 0 ≤ adjacent A B :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg ((A.updateRow j (B i)).det)

/-- The necessary disjunction also holds for singular selected blocks. -/
theorem bad_block (A B : Mat) (x : V) (hx : 5 * energy (A *ᵥ x) < energy (B *ᵥ x)) :
    Admissible (A.det^2) (adjacent A B) (adjacent B A) (B.det^2) :=
  if h : 0 < A.det^2 then
    have h₀ : A.det ≠ 0 := fun e => (by simp [e] at h)
    have hC := chart_mul A B h₀
    have t := neighboring A B _ hC
    necessary _ h t.1 t.2.1 t.2.2 (A *ᵥ x) (by simpa only [mulVec_mulVec, hC] using hx)
  else
    Or.inr ⟨by linarith only [h, adjacent_nonneg A B],
            by linarith only [h, adjacent_nonneg B A]⟩

abbrev Rows := Matrix (Fin 6) (Fin 3) ℝ
abbrev Split := (Fin 3 ⊕ Fin 3) ≃ Fin 6

def topRows (U : Rows) (π : Split) : Mat := U.submatrix (fun i => π (.inl i)) id
def bottomRows (U : Rows) (π : Split) : Mat := U.submatrix (fun i => π (.inr i)) id

/-- The target expressed directly in real quadratic forms.
A split is an ordering of all six rows in two blocks of three. -/
def Bound (U : Rows) : Prop :=
  ∃ π : Split, ∀ x : V, energy x ≤ 6 * energy (topRows U π *ᵥ x)

theorem split_energy (U : Rows) (hU : Uᵀ * U = 1) (π : Split) (x : V) :
    energy (topRows U π *ᵥ x) + energy (bottomRows U π *ᵥ x) = energy x :=
  let f := fun i : Fin 6 => (U *ᵥ x) i * (U *ᵥ x) i
  calc
    _ = ∑ i, f (π i) := (Fintype.sum_sum_type (fun i => f (π i))).symm
    _ = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := π.sum_comp f
    _ = x ⬝ᵥ ((Uᵀ * U) *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec x Uᵀ, vecMul_transpose]
    _ = energy x := by rw [hU, one_mulVec]; rfl

/-- A sufficient certificate, including score zero, applied to a real 6-by-3 matrix. -/
theorem bound_of_score (U : Rows) (hU : Uᵀ * U = 1) (π : Split)
    (hq : 0 < (topRows U π).det^2) (hd : 0 ≤ score (topRows U π) (bottomRows U π))
    (ha : adjacent (topRows U π) (bottomRows U π) < 10 * (topRows U π).det^2 ∨
      adjacent (bottomRows U π) (topRows U π) < 25 * (topRows U π).det^2) :
    Bound U :=
  ⟨π, fun x => by linarith only [good_block _ _ hq hd ha x, split_energy U hU π x]⟩

/-- A counterexample must survive the disjunction at every ordered split. -/
theorem survives (U : Rows) (hU : Uᵀ * U = 1) (h : ¬ Bound U) (π : Split) :
    Admissible ((topRows U π).det^2) (adjacent (topRows U π) (bottomRows U π))
      (adjacent (bottomRows U π) (topRows U π)) ((bottomRows U π).det^2) :=
  have fail : ¬ ∀ x : V, energy x ≤ 6 * energy (topRows U π *ᵥ x) :=
    fun g => h ⟨π, g⟩
  (not_forall.mp fail).elim fun x hx =>
    bad_block _ _ x (by linarith only [hx, split_energy U hU π x])

end GTZ
