import SpectralCut
import UnitaryReduction

namespace LOCC.QuquartTree
open Matrix
noncomputable section

theorem subtract_column {P : Gate} {v : Column} (hp : Face P)
    (norm : vᴴ*v=1) (fixed : P*v=v) :
    let Q := P-v*vᴴ
    Qᴴ = Q ∧ Q*Q=Q ∧ trace Q = trace P-1 := by
  have adj : vᴴ * P = vᴴ := by
    simpa only [conjTranspose_mul,hp.hermitian] using congrArg Matrix.conjTranspose fixed
  have pu : P * (v*vᴴ) = v*vᴴ := by rw [← Matrix.mul_assoc,fixed]
  have up : (v*vᴴ) * P = v*vᴴ := by rw [Matrix.mul_assoc,adj]
  have uu : v*vᴴ*(v*vᴴ) = v*vᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ vᴴ v,norm,Matrix.mul_one]
  have tu : trace (v*vᴴ) = 1 := by rw [trace_mul_comm,norm,trace_one]; simp
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_sub,hp.hermitian,conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hp.projector,pu,up,uu,sub_self,sub_zero]
  · rw [trace_sub,tu]

theorem column_induction (R : Column → Prop) (Inv : Gate → Prop)
    (step : ∀ P, Face P → Inv P → ∃ v : Column,
      vᴴ*v = 1 ∧ P*v = v ∧ R v ∧ Inv (P-v*vᴴ))
    (n : ℕ) (P : Gate) (herm : Pᴴ=P) (proj : P*P=P) (hi : Inv P) (ht : trace P = n) :
    ∃ v : Fin n → Column, (∑ i, v i * (v i)ᴴ) = P ∧
      ∀ i, (v i)ᴴ * v i = 1 ∧ R (v i) := by
  induction n generalizing P with
  | zero =>
    have zero := projector_trace_zero herm proj (by simpa using ht)
    exact ⟨fun i => Fin.elim0 i,by simp [zero],fun i => Fin.elim0 i⟩
  | succ n ih =>
    have nz : P ≠ 0 := by
      intro h
      rw [h,trace_zero] at ht
      exact (Nat.cast_ne_zero.mpr n.succ_ne_zero) ht.symm
    have face : Face P := ⟨herm,proj,nz⟩
    obtain ⟨x,hx,px,rx,inv⟩ := step P face hi
    obtain ⟨hq,sq,tq⟩ := subtract_column face hx px
    have rank : trace (P-x*xᴴ) = (n:ℂ) := by rw [tq,ht,Nat.cast_succ,add_sub_cancel_right]
    obtain ⟨v,total,each⟩ := ih _ hq sq inv rank
    refine ⟨Fin.cons x v,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,total]
      rw [add_comm,sub_add_cancel]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (show xᴴ*x=1 ∧ R x from ⟨hx,rx⟩)
      · simpa using each j

theorem eigen_phase {A : Gate} {v : Column} {a : ℂ}
    (unit : Aᴴ * A = 1) (norm : vᴴ * v = 1) (eigen : A * v = a • v) :
    star a * a = 1 := by
  have sq : (A*v)ᴴ * (A*v) = 1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ A,unit,Matrix.mul_one,norm]
  rw [eigen,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,norm] at sq
  have entry := congrArg (fun X : Matrix Unit Unit ℂ => X () ()) sq
  simpa using entry

theorem eigen_projector {A : Gate} {v : Column} {a : ℂ}
    (unit : Aᴴ*A=1) (norm : vᴴ*v=1) (eigen : A*v=a • v) :
    v*vᴴ*A = A*(v*vᴴ) := by
  have u := eigen_phase unit norm eigen
  have conj : A * (v*vᴴ) * Aᴴ = v*vᴴ := calc
    _ = (A*v) * (A*v)ᴴ := by simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [eigen,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        mul_comm a (star a),u,one_smul]
  have e := congrArg (fun X : Gate => X*A) conj
  change A*(v*vᴴ)*Aᴴ*A = v*vᴴ*A at e
  rw [Matrix.mul_assoc _ Aᴴ A,unit,Matrix.mul_one] at e
  exact e.symm

theorem unitary_frame {A : Gate} (unit : Aᴴ * A = 1) :
    ∃ v : First → Column, (∑ i, v i * (v i)ᴴ) = 1 ∧
      ∀ i, (v i)ᴴ * v i = 1 ∧ ∃ a : ℂ, A * v i = a • v i := by
  let R := fun v : Column => ∃ a : ℂ, A * v = a • v
  let Inv := fun P : Gate => P * A = A * P
  have step (P : Gate) (hp : Face P) (hi : Inv P) :
      ∃ v : Column, vᴴ * v = 1 ∧ P*v = v ∧ R v ∧ Inv (P-v*vᴴ) := by
    obtain ⟨v,a,_,norm,fixed,eigen,_⟩ := common_vector hp unit unit hi hi rfl
    refine ⟨v,norm,fixed,⟨a,eigen⟩,?_⟩
    unfold Inv at *
    rw [Matrix.sub_mul,Matrix.mul_sub,hi,eigen_projector unit norm eigen]
  exact column_induction R Inv step 4 1 one_face.hermitian one_face.projector
    (by simp [Inv]) (by simp [trace_one])

theorem unitary_diagonal {A : Gate} (unit : Aᴴ * A = 1) :
    ∃ V : Gate, ∃ d : First → ℂ, Vᴴ * V = 1 ∧ A = V * diagonal d * Vᴴ := by
  obtain ⟨v,total,each⟩ := unitary_frame unit
  let d := fun i => Classical.choose (each i).2
  let V : Gate := Matrix.of fun i j => v j i ()
  have right : V*Vᴴ=1 := by
    rw [← total]
    apply Matrix.ext
    intro i j
    simp [V,Matrix.mul_apply,Matrix.sum_apply]
  have relation : A * V = V * diagonal d := by
    apply Matrix.ext
    intro i j
    rw [mul_diagonal]
    have e : A * v j = d j • v j := Classical.choose_spec (each j).2
    have entry := congrArg (fun X : Column => X i ()) e
    simpa [V,Matrix.mul_apply,mul_comm] using entry
  exact ⟨V,d,Matrix.mul_eq_one_comm.mp right,
    by rw [← relation,Matrix.mul_assoc,right,Matrix.mul_one]⟩

end
#print axioms unitary_diagonal
end LOCC.QuquartTree
