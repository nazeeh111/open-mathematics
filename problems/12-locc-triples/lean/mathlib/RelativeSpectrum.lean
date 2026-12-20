import FrameReduction
import Exterior
import Mathlib.Tactic.Ring

/-! Opposite eigenvalue pairs for trace-zero special unitaries of order four. -/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

def spectrumFour (a : ℂ) : First → ℂ := ![a,star a,-a,-star a]

theorem antipodal (a b c d : ℂ)
    (ua : star a * a = 1) (ub : star b * b = 1)
    (uc : star c * c = 1) (ud : star d * d = 1) (trace_zero : a+b+c+d=0) :
    a+b=0 ∨ a+c=0 ∨ a+d=0 := by
  have barSum : star a + star b + star c + star d = 0 := by
    simpa only [star_add,star_zero] using congrArg star trace_zero
  have triple : a*b*c + a*b*d + a*c*d + b*c*d = 0 := calc
    _ = a*b*c*(star d*d) + a*b*d*(star c*c) + a*c*d*(star b*b) + b*c*d*(star a*a) := by
      rw [ua,ub,uc,ud]; ring
    _ = (a*b*c*d)*(star a+star b+star c+star d) := by ring
    _ = 0 := by rw [barSum,mul_zero]
  have zero : (a+b)*((a+c)*(a+d))=0 := calc
    _ = a^2*(a+b+c+d)+(a*b*c + a*b*d + a*c*d + b*c*d) := by ring
    _ = 0 := by rw [trace_zero,triple]; ring
  rwa [mul_eq_zero,mul_eq_zero] at zero

private theorem opposite_pair (a x : ℂ) (ha : star a * a = 1)
    (sq : (a*x)^2=1) : x=star a ∨ x= -star a := by
  have eq : x = star a * (a*x) := by rw [← mul_assoc,ha,one_mul]
  rcases sq_eq_one_iff.mp sq with e | e
  · exact Or.inl (by rw [eq,e,mul_one])
  · exact Or.inr (by rw [eq,e,mul_neg,mul_one])

theorem reorder (d : First → ℂ) (hu : ∀ i, star (d i)*d i=1)
    (tr : d 0+d 1+d 2+d 3=0) (det : d 0*d 1*d 2*d 3=1) :
    ∃ e : Equiv.Perm First, d ∘ e = spectrumFour (d 0) := by
  have solve (i j k : First) (p : d i = -d 0) (q : d k = -d j)
      (prod : d 0*d i*d j*d k=1)
      (bij : Function.Bijective (![0,j,i,k] : First → First))
      (alt : Function.Bijective (![0,k,i,j] : First → First)) :
      ∃ e : Equiv.Perm First, d ∘ e = spectrumFour (d 0) := by
    have sq : (d 0*d j)^2 = 1 := by
      rw [← prod,p,q]; ring
    rcases opposite_pair _ _ (hu 0) sq with r | r
    · refine ⟨Equiv.ofBijective _ bij,?_⟩
      change d ∘ (![0,j,i,k] : First → First) = _
      funext u
      rcases LOCC.Six.four u with rfl | rfl | rfl | rfl <;> simp [spectrumFour,p,q,r]
    · refine ⟨Equiv.ofBijective _ alt,?_⟩
      change d ∘ (![0,k,i,j] : First → First) = _
      funext u
      rcases LOCC.Six.four u with rfl | rfl | rfl | rfl <;> simp [spectrumFour,p,q,r]
  rcases antipodal _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3) tr with h | h | h
  · have p := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    have q : d 3 = -d 2 := by
      rw [h,zero_add] at tr
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans tr)
    exact solve 1 2 3 p q det (by decide) (by decide)
  · have p := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    have q : d 3 = -d 1 := by
      rw [add_right_comm (d 0),h,zero_add] at tr
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans tr)
    exact solve 2 1 3 p q (by rw [mul_right_comm (d 0),det]) (by decide) (by decide)
  · have p := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    have q : d 2 = -d 1 := by
      have e : d 1 + d 2 = 0 := by
        calc
          _ = d 0+d 1+d 2+d 3-(d 0+d 3) := by ring
          _ = _ := by rw [tr,h,sub_zero]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
    exact solve 3 1 2 p q (by rw [← det]; ring) (by decide) (by decide)

theorem special_diagonal {A : Gate} (u : Special A) (tr : trace A = 0) :
    ∃ V : Gate, ∃ a : ℂ, Special V ∧ star a * a = 1 ∧
      A = V * diagonal (spectrumFour a) * Vᴴ := by
  obtain ⟨W,d,unit,diag⟩ := unitary_diagonal u.1
  have dunit : (diagonal d)ᴴ * diagonal d = 1 := by
    have eq : Wᴴ * A * W = diagonal d := by
      rw [diag,← Matrix.mul_assoc,← Matrix.mul_assoc,unit,Matrix.one_mul,
        Matrix.mul_assoc,unit,Matrix.mul_one]
    rw [← eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ,Matrix.mul_eq_one_comm.mp unit,Matrix.one_mul,
      ← Matrix.mul_assoc Aᴴ A,u.1,Matrix.one_mul,unit]
  have hu (i : First) : star (d i)*d i = 1 := by
    have at_i := congrArg (fun M : Gate => M i i) dunit
    change ((diagonal d)ᴴ * diagonal d) i i = _ at at_i
    simpa [mul_diagonal] using at_i
  have sum : d 0+d 1+d 2+d 3 = 0 := by
    rw [diag,trace_mul_comm,← Matrix.mul_assoc,unit,Matrix.one_mul,trace_diagonal,
      Fin.sum_univ_four] at tr
    simpa only [add_assoc] using tr
  have product : d 0*d 1*d 2*d 3 = 1 := by
    have h := u.2
    rw [diag,det_mul_right_comm,Matrix.mul_eq_one_comm.mp unit,Matrix.one_mul,
      det_diagonal,Fin.prod_univ_four] at h
    simpa only [mul_assoc] using h
  obtain ⟨e,reord⟩ := reorder d hu sum product
  let X := W.submatrix id e
  have ux : Xᴴ * X = 1 := by
    unfold X
    rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,unit,
      submatrix_one_equiv]
  have xdiag : A = X * diagonal (spectrumFour (d 0)) * Xᴴ := by
    unfold X
    rw [← reord,← submatrix_diagonal_equiv,conjTranspose_submatrix,
      submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id,← diag]
  obtain ⟨c,hc,spec⟩ := special_phase ux
  refine ⟨c • X,d 0,spec,hu 0,?_⟩
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm c (star c),hc,one_smul,← xdiag]

end
#print axioms special_diagonal
end LOCC.QuquartTree
