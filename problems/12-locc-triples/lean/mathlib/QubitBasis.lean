import RankProjector
import Imaginary

namespace LOCC.QuquartTree
open Matrix Complex
noncomputable section

def qubitAxis (N : QubitGate) : Prop := Nᴴ = N ∧ N*N = 1 ∧ trace N = 0

def qubitProjector (N : QubitGate) : QubitGate := (1/2 : ℂ) • ((1 : QubitGate)+N)

theorem normal_axis {n : Three} (h : dot3 n n = 1) :
    qubitAxis (I • imaginary n) := by
  have hh : imaginary n * imaginary n = -(1 : QubitGate) := by
    have eq := imaginary_anti n n
    rw [h,Complex.ofReal_one,mul_one,neg_smul,two_smul] at eq
    apply Matrix.ext
    intro i j
    have hi := congrArg (fun M : QubitGate => M i j) eq
    simp only [Matrix.add_apply,Matrix.neg_apply] at hi ⊢
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [two_mul,two_mul,hi,neg_add]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_smul,imaginary_star,Complex.star_def,Complex.conj_I,neg_smul,
      smul_neg,neg_neg]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hh,Complex.I_mul_I,neg_smul,
      one_smul,neg_neg]
  · rw [trace_smul,imaginary_trace,smul_zero]

theorem normal_anti {n x : Three} (h : dot3 n x = 0) :
    (I • imaginary n) * imaginary x + imaginary x * (I • imaginary n) = 0 := by
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_add,imaginary_anti,h,Complex.ofReal_zero,
    mul_zero,zero_smul,smul_zero]

theorem qubit_projector_vector {N : QubitGate} (h : qubitAxis N) :
    ∃ v : Qubit, vᴴ * v = 1 ∧ v * vᴴ = qubitProjector N := by
  apply rank_one_projector
  · simp [qubitProjector,h.1,conjTranspose_smul]
  · unfold qubitProjector
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,h.2.1,add_comm N (1 : QubitGate),← two_smul ℂ,smul_smul,smul_smul]
    norm_num
  · rw [qubitProjector,trace_smul,trace_add,trace_one,h.2.2]
    norm_num

theorem diagonal_zero {N X : QubitGate} {v : Qubit}
    (h : qubitAxis N) (anti : N*X + X*N = 0)
    (norm : vᴴ*v = 1) (range : v*vᴴ = qubitProjector N) :
    vᴴ * X * v = 0 := by
  have sandwich : qubitProjector N * X * qubitProjector N = 0 := by
    let P := qubitProjector N
    have pn : P*N = P := by
      simp only [P,qubitProjector,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,h.2.1,
        add_comm N (1 : QubitGate)]
    calc
      _ = (1/2:ℂ) • (P*X*(1+N)) := by rw [← Matrix.mul_smul]; rfl
      _ = (1/2:ℂ) • (P*(N*X+X*N)) := by
        rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,← Matrix.mul_assoc P N,pn,
          Matrix.mul_assoc]
      _ = 0 := by rw [anti,Matrix.mul_zero,smul_zero]
  have fix : qubitProjector N * v = v := by
    rw [← range,Matrix.mul_assoc,norm,Matrix.mul_one]
  have adj : vᴴ * qubitProjector N = vᴴ := by
    rw [← range,← Matrix.mul_assoc,norm,Matrix.one_mul]
  calc
    _ = vᴴ * (qubitProjector N * X * qubitProjector N) * v := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,adj,Matrix.mul_assoc _ (qubitProjector N),fix]
    _ = 0 := by rw [sandwich,Matrix.mul_zero,Matrix.zero_mul]

theorem basis_of_axis {N A B C : QubitGate} (h : qubitAxis N)
    (aa : N*A+A*N = 0) (bb : N*B+B*N = 0) (cc : N*C+C*N = 0) :
    ∃ v : Binary → Qubit, IsBasis v ∧
      ∀ c, (v c)ᴴ * A * v c = 0 ∧ (v c)ᴴ * B * v c = 0 ∧ (v c)ᴴ * C * v c = 0 := by
  have neg : qubitAxis (-N) := by simp [qubitAxis,h.1,h.2.1,h.2.2]
  obtain ⟨x,hx,px⟩ := qubit_projector_vector h
  obtain ⟨y,hy,py⟩ := qubit_projector_vector neg
  have neganti (X : QubitGate) (a : N*X+X*N = 0) : (-N)*X+X*(-N) = 0 := by
    rw [Matrix.neg_mul,Matrix.mul_neg,← neg_add,a,neg_zero]
  refine ⟨![x,y],?_,?_⟩
  · unfold IsBasis
    rw [Fin.sum_univ_two]
    change x*xᴴ + y*yᴴ = 1
    rw [px,py,qubitProjector,qubitProjector,← smul_add,add_add_add_comm,
      add_neg_cancel,add_zero,← two_smul ℂ,smul_smul]
    norm_num
  · intro c
    rcases binary_cases c with rfl | rfl
    · exact ⟨diagonal_zero h aa hx px,diagonal_zero h bb hx px,diagonal_zero h cc hx px⟩
    · exact ⟨diagonal_zero neg (neganti A aa) hy py,diagonal_zero neg (neganti B bb) hy py,
        diagonal_zero neg (neganti C cc) hy py⟩

/-- A vanishing real Gram cycle gives an actual common qubit measurement. -/
theorem basis_of_cycle {A B C : QubitGate}
    (qa : quat A) (qb : quat B) (qc : quat C)
    (ta : trace A = 0) (tb : trace B = 0) (tc : trace C = 0)
    (h : (trace (A*B*C)).re = 0) :
    ∃ v : Binary → Qubit, IsBasis v ∧
      ∀ c, (v c)ᴴ * A * v c = 0 ∧ (v c)ᴴ * B * v c = 0 ∧ (v c)ᴴ * C * v c = 0 := by
  obtain ⟨a,rfl⟩ := imaginary_of_traceless qa ta
  obtain ⟨b,rfl⟩ := imaginary_of_traceless qb tb
  obtain ⟨c,rfl⟩ := imaginary_of_traceless qc tc
  rw [imaginary_cycle] at h
  obtain ⟨m,hm,ma,mb,mc⟩ :=
    unit_normal ((mul_eq_zero.mp h).resolve_left (by norm_num))
  exact basis_of_axis (normal_axis hm) (normal_anti ma) (normal_anti mb) (normal_anti mc)

end
#print axioms basis_of_cycle
end LOCC.QuquartTree
