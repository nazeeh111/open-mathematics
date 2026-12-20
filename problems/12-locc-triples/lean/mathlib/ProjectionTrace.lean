import Chart
import PhysicalSplit

namespace LOCC.Six
open Matrix Complex LOCC.QuquartTree
noncomputable section

theorem gamma_add_left (x y z : V) : gamma (x+y) z = gamma x z + gamma y z := by
  rw [gamma,gamma,gamma,J_add,conjTranspose_add,Matrix.mul_add,smul_add]

theorem gamma_smul_left (a : ℝ) (w x : V) : gamma (a • w) x = (a:ℂ) • gamma w x := by
  rw [gamma,gamma,J_smul,conjTranspose_smul,Complex.star_def,conj_ofReal,
    Matrix.mul_smul,smul_comm]

theorem support_rotation {x y : V} (hx : dot x x = 1) (hy : dot y y = 1)
    (orth : dot x y = 0) (a b : ℝ) (unit : a^2+b^2=1) :
    supportP (a • x+b • y) (a • y-b • x) = supportP x y := by
  have diag (w : V) (h : dot w w = 1) : gamma w w = I • (1:Gate) := by
    rw [gamma,J_unit' h]
  have rev : gamma y x = -gamma x y := by
    have eq := clifford y x
    rw [dot_comm y x,orth,Complex.ofReal_zero,mul_zero,zero_smul] at eq
    rw [gamma,gamma,eq_neg_of_add_eq_zero_left eq,smul_neg,neg_neg]
  have norm : (a:ℂ)*a + (b:ℂ)*b = 1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,← pow_two,← pow_two,
      unit,Complex.ofReal_one]
  have eq : gamma (a • x+b • y) (a • y-b • x) = gamma x y := by
    rw [sub_eq_add_neg,← neg_smul,gamma_add_left,gamma_smul_left,gamma_smul_left,
      gamma_add,gamma_add,gamma_smul,gamma_smul,gamma_smul,gamma_smul,
      diag x hx,diag y hy,rev,Complex.ofReal_neg]
    simp only [smul_add,neg_smul,smul_neg,neg_neg]
    simp only [smul_smul]
    calc
      _ = ((a:ℂ)*a+(b:ℂ)*b) • gamma x y := by
        rw [add_smul]
        simp only [mul_left_comm (b:ℂ) (a:ℂ)]
        abel
      _ = _ := by rw [norm,one_smul]
  unfold supportP
  rw [eq]

theorem support_image {U : Gate} (h : Special U) (x y : V) :
    U * supportP x y * Uᴴ = supportP (act U x) (act U y) := by
  have eq : gamma (act U x) (act U y) = U * gamma x y * Uᴴ := by
    rw [gamma,gamma,action_J h,action_J h,conjTranspose_mul,conjTranspose_mul,
      Matrix.mul_smul,Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ (Uᵀ)ᴴ,unit_transpose h.1,Matrix.one_mul]
  unfold supportP halfProjector
  rw [eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    Matrix.mul_eq_one_comm.mp h.1]

theorem support_canonical {x y : V} (hx : dot x x = 1) (hy : dot y y = 1)
    (orth : dot x y = 0) (a b : ℝ) (unit : a^2+b^2=1)
    {U : Gate} (h : Special U) {w : V} (relation : act Uᴴ w = a • x + b • y) :
    U * supportP x y * Uᴴ = supportP w (act U (a • y-b • x)) := by
  rw [← support_rotation hx hy orth a b unit,support_image h,← relation,act_adjoint' h]

private theorem area_conjugate {x y : ℂ} (h : ip (I*x) y = 0) :
    y*star x-star y*x = 0 := by
  simp [ip] at h
  apply Complex.ext <;> simp [mul_re,mul_im]
  nlinarith only [h]

set_option maxHeartbeats 2000000 in
private theorem diagonal_formula (a : ℂ) (x y : V) :
    trace ((J y*(J x)ᴴ) * diagonal (spectrumFour a)) =
      (a+star a)*(y.1*star x.1 - star y.1*x.1) +
      (a-star a)*(y.2.2*star x.2.2 - star y.2.2*x.2.2) := by
  simp only [trace,Fin.sum_univ_four,diag_apply,mul_diagonal]
  simp only [Matrix.mul_apply,Fin.sum_univ_four,Matrix.conjTranspose_apply]
  simp [J,skew,spectrumFour]
  ring

theorem Chart.compressed_trace {U : Gate} (D : Chart U) (tr : trace U=0)
    (x y : V) (areas : ∀ b, (D.signed b).area x y = 0) :
    trace (supportP x y * U) = 0 := by
  let W := D.frame
  let X := act Wᴴ x
  let Y := act Wᴴ y
  let M := diagonal (spectrumFour D.a)
  have diag : U = W * M * Wᴴ := D.diagonalization
  have unit : Wᴴ*W=1 := D.special.1
  have e : trace M = 0 := by
    rw [diag,trace_mul_comm,← Matrix.mul_assoc,unit,Matrix.one_mul] at tr
    exact tr
  have p : ip (I*X.1) Y.1 = 0 := areas true
  have n : ip (I*X.2.2) Y.2.2 = 0 := areas false
  have q : trace (J Y*(J X)ᴴ*M) = 0 := by
    rw [diagonal_formula,area_conjugate p,area_conjugate n,mul_zero,mul_zero,add_zero]
  have compressed : trace (supportP X Y * M) = 0 := by
    rw [supportP,halfProjector,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,gamma,
      Matrix.smul_mul,trace_smul,trace_add,trace_smul,e,q,smul_zero,add_zero,smul_zero]
  have rel : supportP X Y = Wᴴ * supportP x y * W := by
    simpa [W,X,Y] using (support_image D.special.adjoint x y).symm
  rw [rel] at compressed
  calc
    _ = trace (supportP x y * (W*M*Wᴴ)) := congrArg (fun T => trace (supportP x y*T)) diag
    _ = 0 := by
      rw [← Matrix.mul_assoc,trace_mul_comm]
      simpa only [Matrix.mul_assoc] using compressed

theorem trace_by_pairs {U : Input} (normal : normalized U) {P : Gate}
    (herm : Pᴴ=P) (trW : trace (P*U 1)=0) (trV : trace (P*U 2)=0)
    (trR : trace ((U 1*P*(U 1)ᴴ)*(U 2*(U 1)ᴴ))=0) :
    ∀ i j, i ≠ j → trace (P*((U i)ᴴ * U j))=0 := by
  have t₁ : trace (P*((U 1)ᴴ * U 2))=0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm] at trR
    simp only [Matrix.mul_assoc] at trR
    rw [← Matrix.mul_assoc (U 1)ᴴ (U 1),normal.1.1,Matrix.one_mul] at trR
    exact trR
  have rev {i j : Label} (h : trace (P*((U i)ᴴ * U j))=0) :
      trace (P*((U j)ᴴ * U i))=0 := by
    have e := congrArg star h
    rw [← trace_conjTranspose,star_zero,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,herm,trace_mul_comm] at e
    exact e
  have t₀ : trace (P*((U 0)ᴴ * U 1))=0 := by rw [normal.2.1,conjTranspose_one,Matrix.one_mul,trW]
  have t₂ : trace (P*((U 0)ᴴ * U 2))=0 := by rw [normal.2.1,conjTranspose_one,Matrix.one_mul,trV]
  have all : ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  intro i j ne
  rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact t₀
  · exact t₂
  · exact rev t₀
  · exact (ne rfl).elim
  · exact t₁
  · exact rev t₂
  · exact rev t₁
  · exact (ne rfl).elim

end
#print axioms Chart.compressed_trace
end LOCC.Six
