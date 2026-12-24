import Cubic.IrregularData

/-! Inertia certificates for the six-spin matrix. -/
noncomputable section
namespace Cubic.Irregular
open Matrix Finset
open scoped Matrix

private noncomputable def form {ι : Type*} (x y z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => 131072 * x i * x j - y i * y j - z i * z j

private lemma transformed {ι : Type*} (L : Matrix ι (Fin 6) ℝ) :
    L * M * Lᵀ = form (L *ᵥ fun i => (a i : ℝ)) (L *ᵥ fun i => (b i : ℝ))
      (L *ᵥ fun i => (c i : ℝ)) := by
  ext i j
  simp only [mul_apply,transpose_apply,interaction,form,of_apply,mulVec,dotProduct]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro t _
  ring

private lemma unique {x y z d : Fin 6 → ℝ}
    (h : diagonal d = form x y z) (i j : Fin 6) (hi : 0 < d i) (hj : 0 < d j) : i = j := by
  by_contra hij
  have hd (t : Fin 6) : d t = 131072 * x t * x t - y t * y t - z t * z t := by
    rw [← diagonal_apply_eq d t,h]
    rfl
  have he : 0 = 131072 * x i * x j - y i * y j - z i * z j := by
    rw [← diagonal_apply_ne d hij,h]
    rfl
  have hx : x j ≠ 0 := by
    intro hz
    rw [hd j,hz] at hj
    linarith only [hj,sq_nonneg (y j),sq_nonneg (z j)]
  have hp := mul_pos hi (sq_pos_of_ne_zero hx)
  have hn := mul_nonneg hj.le (sq_nonneg (x i))
  rw [hd i] at hp
  rw [hd j] at hn
  linarith only [hp,hn,congrArg (fun t => 2 * x i * x j * t) he,
    sq_nonneg (x i * y j - x j * y i),sq_nonneg (x i * z j - x j * z i)]

theorem one_positive {U : Matrix (Fin 6) (Fin 6) ℝ} {d : Fin 6 → ℝ}
    (he : M = U * diagonal d * Uᵀ) (hd : Uᵀ * M * U = diagonal d) :
    (univ.filter fun i => 0 < d i).card = 1 := by
  have hp : ∃ i, 0 < d i := by
    by_contra! hn
    apply not_le.mpr (positive 0 0)
    rw [he,mul_apply]
    apply sum_nonpos
    intro i _
    rw [mul_diagonal,transpose_apply]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (hn i) (sq_nonneg (U 0 i))]
  obtain ⟨k,hk⟩ := hp
  have h := transformed Uᵀ
  rw [transpose_transpose,hd] at h
  refine card_eq_one.mpr ⟨k,Finset.ext fun i => ?_⟩
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun hi => unique h i k hi hk, fun hi => hi.symm ▸ hk⟩

/-- A three-dimensional factorization and a nonsingular compression. -/
theorem rank_certificates :
    (∃ X : Matrix (Fin 6) (Fin 3) ℝ, ∃ Y : Matrix (Fin 3) (Fin 6) ℝ, M = X * Y) ∧
    (∃ T : Matrix (Fin 3) (Fin 6) ℝ,
      T * M * Tᵀ = diagonal ![(524288 : ℝ),-262144,-262144]) := by
  constructor
  · refine ⟨Matrix.of fun i => ![131072 * (a i : ℝ),-(b i : ℝ),-(c i : ℝ)],
      Matrix.of ![fun i => (a i : ℝ),fun i => (b i : ℝ),fun i => (c i : ℝ)],?_⟩
    ext i j
    simp [interaction,mul_apply,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]
  · let T : Matrix (Fin 3) (Fin 6) ℝ :=
      Matrix.of ![![1,1,0,0,0,0], ![1,-1,0,0,0,0], ![-1,1,4,-4,0,0]]
    have ha : T *ᵥ (fun i => (a i : ℝ)) = ![2,0,0] := by
      ext i
      fin_cases i <;> norm_num [T,a,mulVec,dotProduct,Fin.sum_univ_succ]
    have hb : T *ᵥ (fun i => (b i : ℝ)) = ![0,512,0] := by
      ext i
      fin_cases i <;> norm_num [T,b,mulVec,dotProduct,Fin.sum_univ_succ]
    have hc : T *ᵥ (fun i => (c i : ℝ)) = ![0,0,512] := by
      ext i
      fin_cases i <;> norm_num [T,c,mulVec,dotProduct,Fin.sum_univ_succ]
    refine ⟨T,?_⟩
    rw [transformed,ha,hb,hc]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [form,diagonal_apply]

end Cubic.Irregular
