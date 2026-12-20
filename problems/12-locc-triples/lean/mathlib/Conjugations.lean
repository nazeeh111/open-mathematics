import FrameReduction
import Bar
import BranchTree

namespace LOCC.QuquartTree
open Matrix
noncomputable section

structure ConjugationMatrix (K : Gate) : Prop where
  symmetric : Kᵀ = K
  unit : Kᴴ*K=1

theorem ConjugationMatrix.conj {K : Gate} (h : ConjugationMatrix K) : bar K = Kᴴ :=
  (congrArg bar h.symmetric).symm

theorem ConjugationMatrix.square {K : Gate} (h : ConjugationMatrix K) :
    K*bar K=1 := by rw [h.conj, Matrix.mul_eq_one_comm.mp h.unit]

def reflected (K : Gate) (v : Column) := K * bar v

theorem reflect_twice {K : Gate} (hk : ConjugationMatrix K) (v : Column) :
    reflected K (reflected K v) = v := by
  unfold reflected
  rw [bar_mul,bar_bar,← Matrix.mul_assoc,hk.square,Matrix.one_mul]

theorem reflect_eigen {K A : Gate} {v : Column} {a : ℂ}
    (unit : Aᴴ*A=1) (compatible : A*K = K*Aᵀ)
    (norm : vᴴ*v=1) (eigen : A*v=a • v) :
    A * reflected K v = a • reflected K v := by
  have eig : Aᴴ*v = star a • v := by
    have h : Aᴴ*(A*v) = v := by rw [← Matrix.mul_assoc,unit,Matrix.one_mul]
    have ha := eigen_phase unit norm eigen
    calc
      _ = (star a * a) • (Aᴴ*v) := by rw [ha,one_smul]
      _ = _ := by rw [MulAction.mul_smul,← Matrix.mul_smul,← eigen,h]
  unfold reflected
  rw [← Matrix.mul_assoc,compatible,Matrix.mul_assoc]
  rw [show Aᵀ = bar Aᴴ by simp [bar]]
  rw [← bar_mul,eig,bar_scale,star_star,Matrix.mul_smul]

theorem reflected_projector {K : Gate} {v : Column} {a : ℂ}
    (hk : ConjugationMatrix K) (norm : vᴴ*v=1)
    (reflect : reflected K v = a • v) : K * bar (v*vᴴ) = v*vᴴ*K := by
  have un : (bar v)ᴴ*bar v=1 := by rw [bar_adjoint,← bar_mul,norm,bar_unit]
  have u : (a • v)ᴴ*(a • v)=1 := by
    rw [← reflect,reflected,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Kᴴ K,hk.unit,Matrix.mul_one,un]
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,norm] at u
  have ha : star a * a = 1 := by
    simpa using congrArg (fun X : Matrix Unit Unit ℂ => X () ()) u
  have eq : K * bar (v*vᴴ) * Kᴴ = v*vᴴ := calc
    _ = (reflected K v)*(reflected K v)ᴴ := by
      simp only [reflected,bar_mul,conjTranspose_mul,bar_adjoint,Matrix.mul_assoc]
    _ = _ := by
      rw [reflect,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        mul_comm a (star a),ha,one_smul]
  calc
    _ = (K * bar (v*vᴴ) * Kᴴ) * K := by rw [Matrix.mul_assoc _ Kᴴ K,hk.unit,Matrix.mul_one]
    _ = _ := by rw [eq]

theorem joint_real_vector {A B K P : Gate}
    (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) (ab : A*B=B*A)
    (hk : ConjugationMatrix K) (ak : A*K=K*Aᵀ) (bk : B*K=K*Bᵀ)
    (hp : Face P) (pa : P*A=A*P) (pb : P*B=B*P)
    (pk : K*bar P=P*K) :
    ∃ v : Column, ∃ r s t : ℂ, vᴴ*v=1 ∧ P*v=v ∧ A*v=r • v ∧ B*v=s • v ∧
      reflected K v=t • v := by
  obtain ⟨v,r,s,norm,fixed,av,bv⟩ := common_vector hp ha hb pa pb ab
  let w := reflected K v
  have aw := reflect_eigen ha ak norm av
  have bw := reflect_eigen hb bk norm bv
  have pw : P*w=w := by
    unfold w reflected
    rw [← Matrix.mul_assoc,← pk,Matrix.mul_assoc,← bar_mul,fixed]
  by_cases z : v+w=0
  · refine ⟨v,r,s,-1,norm,fixed,av,bv,?_⟩
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans z)
  obtain ⟨u,_,norm'⟩ := vector_scale z
  have ref : K * bar (v+w) = v+w := by
    rw [bar_add,Matrix.mul_add]
    change w + reflected K (reflected K v) = _
    rw [reflect_twice hk,add_comm]
  refine ⟨_,r,s,1,norm',?_,?_,?_,?_⟩
  · rw [Matrix.mul_smul,Matrix.mul_add,fixed,pw]
  · change A*w = r • w at aw
    rw [Matrix.mul_smul,Matrix.mul_add,av,aw,← smul_add,smul_comm]
  · change B*w = s • w at bw
    rw [Matrix.mul_smul,Matrix.mul_add,bv,bw,← smul_add,smul_comm]
  · rw [reflected,bar_scale,Matrix.mul_smul,ref,one_smul]
    simp

theorem joint_real_frame {A B K : Gate}
    (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) (ab : A*B=B*A)
    (hk : ConjugationMatrix K) (ak : A*K=K*Aᵀ) (bk : B*K=K*Bᵀ) :
    ∃ v : First → Column, (∑ i, v i * (v i)ᴴ) = 1 ∧
      ∀ i, (v i)ᴴ * v i=1 ∧ (∃ r s t : ℂ, A*v i=r • v i ∧ B*v i=s • v i ∧
        reflected K (v i)=t • v i) := by
  let R := fun v : Column => ∃ r s t : ℂ, A*v=r • v ∧ B*v=s • v ∧ reflected K v=t • v
  let Inv := fun P : Gate => P*A=A*P ∧ P*B=B*P ∧ K * bar P = P*K
  have step (P : Gate) (hp : Face P) (hi : Inv P) :
      ∃ v : Column, vᴴ*v=1 ∧ P*v=v ∧ R v ∧ Inv (P-v*vᴴ) := by
    obtain ⟨pa,pb,pk⟩ := hi
    obtain ⟨v,r,s,t,norm,fixed,av,bv,kv⟩ :=
      joint_real_vector ha hb ab hk ak bk hp pa pb pk
    refine ⟨v,norm,fixed,⟨r,s,t,av,bv,kv⟩,?_,?_,?_⟩
    · rw [Matrix.sub_mul,Matrix.mul_sub,pa,eigen_projector ha norm av]
    · rw [Matrix.sub_mul,Matrix.mul_sub,pb,eigen_projector hb norm bv]
    · rw [bar_sub,Matrix.mul_sub,Matrix.sub_mul,pk,reflected_projector hk norm kv]
  exact column_induction R Inv step 4 1 one_face.hermitian one_face.projector
    (by simp [Inv,bar_unit]) (by simp [trace_one])

theorem simultaneous_conjugations {K L M : Gate}
    (hK : ConjugationMatrix K) (hL : ConjugationMatrix L) (hM : ConjugationMatrix M)
    (symmetric : (K*bar L*M)ᵀ = K*bar L*M) :
    ∃ v : First → Column, (∑ i, v i * (v i)ᴴ) = 1 ∧
      ∀ i, (v i)ᴴ * v i=1 ∧
        (∃ r : ℂ, reflected K (v i)=r • v i) ∧
        (∃ s : ℂ, reflected L (v i)=s • v i) ∧
        (∃ t : ℂ, reflected M (v i)=t • v i) := by
  let A := K*bar L
  let B := M*bar L
  have composed (T : Gate) (hT : ConjugationMatrix T) :
      (T*bar L)ᴴ*(T*bar L)=1 ∧ T*bar L*L=L*(T*bar L)ᵀ := by
    have cancel : bar L * L = 1 := by rw [hL.conj,hL.unit]
    constructor
    · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Tᴴ T,hT.unit,
        Matrix.mul_one,hL.conj,conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp hL.unit]
    · rw [Matrix.mul_assoc,cancel,Matrix.mul_one,transpose_mul,hT.symmetric,bar_transpose,
        ← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hL.unit,Matrix.one_mul]
  have commute : A*B=B*A := by
    have eq : M * bar L * K = K * bar L * M := by
      rw [transpose_mul,transpose_mul,hK.symmetric,hM.symmetric,bar_transpose,
        ← hL.conj,← Matrix.mul_assoc] at symmetric
      exact symmetric
    unfold A B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc (M*bar L),eq]
  obtain ⟨v,total,each⟩ := joint_real_frame (composed K hK).1 (composed M hM).1
    commute hL (composed K hK).2 (composed M hM).2
  refine ⟨v,total,?_⟩
  intro i
  obtain ⟨norm,r,s,t,ar,bs,lt⟩ := each i
  have derive (T : Gate) (a : ℂ) (eig : T*bar L*v i=a • v i) :
      reflected T (v i)= (t*a) • v i := by
    calc
      _ = T*bar L*reflected L (v i) := by
        rw [reflected,reflected,Matrix.mul_assoc,← Matrix.mul_assoc (bar L),
          hL.conj,hL.unit,Matrix.one_mul]
      _ = _ := by rw [lt,Matrix.mul_smul,eig,smul_smul]
  exact ⟨norm,⟨_,derive K r ar⟩,⟨t,lt⟩,⟨_,derive M s bs⟩⟩

end
#print axioms simultaneous_conjugations
end LOCC.QuquartTree
