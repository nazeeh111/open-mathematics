import PhysicalTree
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LOCC.QuquartTree
open Matrix
noncomputable section

variable {n : Type} [Fintype n]

theorem vector_scale {v : Matrix n Unit ℂ} (nv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ((c:ℂ) • v)ᴴ * ((c:ℂ) • v) = 1 := by
  let d := ∑ i, Complex.normSq (v i ())
  have eq : (vᴴ * v) () () = (d:ℂ) := by
    simp only [d,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_sum]
  have pos : 0 < d := by
    by_contra! h
    apply nv
    apply Matrix.ext
    intro i j
    cases j
    have hle := Finset.single_le_sum (f := fun k => Complex.normSq (v k ()))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans h) (Complex.normSq_nonneg _))
  let c := (Real.sqrt d)⁻¹
  have inv : c*(c*d) = 1 := by
    rw [← mul_assoc,← pow_two,show c^2 = d⁻¹ by
      rw [show c = (Real.sqrt d)⁻¹ from rfl,inv_pow,Real.sq_sqrt pos.le]]
    exact inv_mul_cancel₀ pos.ne'
  refine ⟨c,inv_pos.mpr (Real.sqrt_pos.mpr pos),?_⟩
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  cases i
  cases j
  simp [eq,← Complex.ofReal_mul,inv]

theorem projector_vector {P : Matrix n n ℂ} (proj : P * P = P) (ne : P ≠ 0) :
    ∃ v : Matrix n Unit ℂ, vᴴ * v = 1 ∧ P * v = v := by
  let col (i : n) := Matrix.of fun j (_ : Unit) => P j i
  have any : ∃ i, col i ≠ 0 := by
    by_contra! none
    apply ne
    apply Matrix.ext
    intro r s
    exact congrArg (fun v : Matrix n Unit ℂ => v r ()) (none s)
  obtain ⟨i,hi⟩ := any
  have fixed : P * col i = col i := by
    apply Matrix.ext
    intro r s
    change (P * P) r i = _
    rw [proj]; rfl
  obtain ⟨c,_,normal⟩ := vector_scale hi
  exact ⟨_,normal,by rw [Matrix.mul_smul,fixed]⟩

theorem projector_trace_zero {P : Matrix n n ℂ} (herm : Pᴴ = P)
    (proj : P * P = P) (tr : trace P = 0) : P = 0 := by
  have eq : (trace (Pᴴ * P)).re = 0 := by rw [herm,proj,tr,Complex.zero_re]
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.re_sum,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re] at eq
  apply Matrix.ext
  intro i j
  have hle := Finset.single_le_sum (f := fun k => Complex.normSq (P k j))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have sum := Finset.single_le_sum (f := fun r => ∑ k, Complex.normSq (P k r))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (Finset.mem_univ j)
  rw [eq] at sum
  exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans sum) (Complex.normSq_nonneg _))

theorem rank_one_projector {P : Matrix n n ℂ} (herm : Pᴴ = P) (proj : P * P = P)
    (tr : trace P = 1) : ∃ v : Matrix n Unit ℂ, vᴴ * v = 1 ∧ v * vᴴ = P := by
  have ne : P ≠ 0 := by
    intro h
    rw [h, trace_zero] at tr
    exact zero_ne_one tr
  obtain ⟨v,norm,fixed⟩ := projector_vector proj ne
  have adj : vᴴ * P = vᴴ := by
    simpa only [conjTranspose_mul,herm] using congrArg Matrix.conjTranspose fixed
  let U := v * vᴴ
  have hu : Uᴴ = U := by simp [U,conjTranspose_mul]
  have pu : P * U = U := by rw [show U = v*vᴴ from rfl,← Matrix.mul_assoc,fixed]
  have up : U * P = U := by rw [show U = v*vᴴ from rfl,Matrix.mul_assoc,adj]
  have uu : U * U = U := by
    rw [show U = v*vᴴ from rfl,← Matrix.mul_assoc,Matrix.mul_assoc _ vᴴ v,
      norm,Matrix.mul_one]
  have tu : trace U = 1 := by
    rw [show U = v*vᴴ from rfl,trace_mul_comm,norm,trace_one]
    simp
  have zero : P - U = 0 := by
    apply projector_trace_zero
    · rw [conjTranspose_sub,herm,hu]
    · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,proj,pu,up,uu,sub_self,sub_zero]
    · rw [trace_sub,tr,tu,sub_self]
  exact ⟨v,norm,(sub_eq_zero.mp zero).symm⟩

end
#print axioms rank_one_projector
end LOCC.QuquartTree
