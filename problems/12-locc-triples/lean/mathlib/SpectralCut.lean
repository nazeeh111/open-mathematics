import RankProjector
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Tactic.Abel

/-!
A common eigenvector of two commuting unitaries in a reducing subspace.
All objects are ordinary four-dimensional complex matrices.  Cutting by a
Hermitian spectral projection preserves *every* prior commutation relation,
so no assumption of simple eigenvalues is needed.
-/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

structure Face (P : Gate) : Prop where
  hermitian : Pᴴ = P
  projector : P * P = P
  nonzero : P ≠ 0

theorem one_face : Face 1 := ⟨by simp, by simp, one_ne_zero⟩

theorem eigen_projection {H : Gate} (herm : Hᴴ = H) (nz : H ≠ 0) :
    ∃ Q : Gate, ∃ r : ℂ, Face Q ∧ r ≠ 0 ∧ H * Q = r • Q ∧
      ∀ S : Gate, H * S = S * H → Q * S = S * Q := by
  classical
  have hh : H.IsHermitian := herm
  let V : Gate := hh.eigenvectorUnitary
  let d : First → ℂ := RCLike.ofReal ∘ hh.eigenvalues
  have unit : Vᴴ * V = 1 := unitary.coe_star_mul_self hh.eigenvectorUnitary
  have alt : V * Vᴴ = 1 := unitary.coe_mul_star_self hh.eigenvectorUnitary
  have spec : H = V * diagonal d * Vᴴ := hh.spectral_theorem
  have some : ∃ i, d i ≠ 0 := by
    by_contra! van
    have z : d = 0 := funext van
    apply nz
    rw [spec,z]
    change V * diagonal (fun _ : First => (0:ℂ)) * Vᴴ = 0
    rw [diagonal_zero,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨j,hj⟩ := some
  let m : First → ℂ := fun i => if d i = d j then 1 else 0
  let D := diagonal m
  let Q := V * D * Vᴴ
  have fixed : D j j = 1 := by simp [D,m]
  have diag : Dᴴ = D := by
    apply Matrix.ext
    intro a b
    by_cases h : a = b
    · subst b
      simp [D,m]
    · simp [D,diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]
  have sq : D * D = D := by
    unfold D
    rw [diagonal_mul_diagonal]
    apply congrArg (fun p : First → ℂ => diagonal p)
    funext i
    by_cases h : d i = d j <;> simp [m,h]
  have extract (T : Gate) : Vᴴ * (V * T * Vᴴ) * V = T := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,unit,Matrix.one_mul,
      Matrix.mul_assoc,unit,Matrix.mul_one]
  have ne : Q ≠ 0 := by
    intro h
    have e : Vᴴ * Q * V = D := extract D
    rw [h,Matrix.mul_zero,Matrix.zero_mul] at e
    rw [← e,Matrix.zero_apply] at fixed
    exact zero_ne_one fixed
  have conjugate (X Y : Gate) :
      V * X * Vᴴ * (V * Y * Vᴴ) = V * (X*Y) * Vᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (V*X) Vᴴ V,unit,
      Matrix.mul_one,Matrix.mul_assoc V X Y]
  have face : Face Q := by
    refine ⟨?_,?_,ne⟩
    · simp only [Q,conjTranspose_mul,conjTranspose_conjTranspose,diag,Matrix.mul_assoc]
    · unfold Q
      rw [conjugate,sq]
  have eig : diagonal d * D = d j • D := by
    unfold D
    rw [diagonal_mul_diagonal]
    apply Matrix.ext
    intro i k
    by_cases eq : i = k
    · subst k
      by_cases same : d i = d j <;> simp [m,same]
    · simp [diagonal_apply_ne _ eq]
  refine ⟨Q,d j,face,hj,?_,?_⟩
  · rw [spec]
    unfold Q
    rw [conjugate,eig,Matrix.mul_smul,Matrix.smul_mul]
  · intro S commute
    let Y := Vᴴ * S * V
    have reconstruct : S = V * Y * Vᴴ := by
      unfold Y
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,alt,Matrix.one_mul,Matrix.mul_assoc,
        alt,Matrix.mul_one]
    have dc : diagonal d * Y = Y * diagonal d := by
      rw [spec,reconstruct,conjugate,conjugate] at commute
      exact (extract _).symm.trans ((congrArg (fun T : Gate => Vᴴ*T*V) commute).trans
        (extract _))
    have mc : D * Y = Y * D := by
      apply Matrix.ext
      intro i k
      have e := congrArg (fun M : Gate => M i k) dc
      change (diagonal d * Y) i k = (Y * diagonal d) i k at e
      rw [diagonal_mul,mul_diagonal] at e
      unfold D
      rw [diagonal_mul,mul_diagonal]
      by_cases h : d i = d k
      · simp [m,h,mul_comm]
      · have z : Y i k = 0 := by
          apply (mul_eq_zero.mp (show (d i-d k)*Y i k = 0 from ?_)).resolve_left
            (sub_ne_zero.mpr h)
          rw [sub_mul,e,mul_comm,sub_self]
        rw [z,mul_zero,zero_mul]
    rw [reconstruct]
    unfold Q
    rw [conjugate,conjugate,mc]

theorem refine_hermitian {P H : Gate} (hp : Face P)
    (herm : Hᴴ = H) (comm : P*H = H*P) :
    ∃ Q : Gate, ∃ r : ℂ, Face Q ∧ P*Q = Q ∧ H*Q = r • Q ∧
      ∀ S : Gate, P*S = S*P → H*S = S*H → Q*S = S*Q := by
  by_cases z : H*P = 0
  · exact ⟨P,0,hp,hp.projector,by rw [z,zero_smul],fun _ h _ => h⟩
  have hermprod : (H*P)ᴴ = H*P := by rw [conjTranspose_mul,hp.hermitian,herm,comm]
  obtain ⟨Q,r,hq,nr,eigen,central⟩ := eigen_projection hermprod z
  have stable : P*(H*P) = H*P := by
    rw [← Matrix.mul_assoc,comm,Matrix.mul_assoc,hp.projector]
  have inside : P * Q = Q := by
    apply smul_right_injective _ nr
    change r • (P*Q) = r • Q
    rw [← Matrix.mul_smul,← eigen,← Matrix.mul_assoc,stable]
  refine ⟨Q,r,hq,inside,?_,?_⟩
  · rwa [Matrix.mul_assoc,inside] at eigen
  · intro S sp sh
    apply central
    rw [Matrix.mul_assoc,sp,← Matrix.mul_assoc,sh,Matrix.mul_assoc]

theorem commute_adjoint {U S : Gate} (unit : Uᴴ * U = 1)
    (commute : U * S = S * U) : Uᴴ * S = S * Uᴴ := by
  have other := Matrix.mul_eq_one_comm.mp unit
  calc
    _ = Uᴴ * (S * U) * Uᴴ := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,other,Matrix.mul_one]
    _ = _ := by rw [← commute,← Matrix.mul_assoc,unit,Matrix.one_mul]

theorem refine_unitary {P U : Gate} (hp : Face P)
    (unit : Uᴴ * U = 1) (comm : P*U = U*P) :
    ∃ Q : Gate, ∃ z : ℂ, Face Q ∧ P*Q = Q ∧ U*Q = z • Q ∧
      ∀ S : Gate, P*S = S*P → U*S = S*U → Q*S = S*Q := by
  let H := U+Uᴴ
  let K := Complex.I • (Uᴴ-U)
  have hH : Hᴴ = H := by simp [H,add_comm]
  have hK : Kᴴ = K := by
    simp only [K,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have ck (S : Gate) (hs : U*S = S*U) : H*S = S*H ∧ K*S = S*K := by
    have adj := commute_adjoint unit hs
    constructor
    · unfold H
      rw [Matrix.add_mul,Matrix.mul_add,hs,adj]
    · unfold K
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,hs,adj]
  have cp := ck P comm.symm
  have uk : U*K = K*U := (ck U rfl).2.symm
  obtain ⟨R,r,hr,pr,er,cr⟩ := refine_hermitian hp hH cp.1.symm
  obtain ⟨Q,s,hq,rq,eq,cq⟩ :=
    refine_hermitian hr hK (cr K cp.2.symm (ck K uk).1)
  have pq : P * Q = Q := by
    have e : P * R * Q = Q := by rw [pr,rq]
    rwa [Matrix.mul_assoc,rq] at e
  have hq' : H * Q = r • Q := by
    have e : H * R * Q = r • Q := by rw [er,Matrix.smul_mul,rq]
    rwa [Matrix.mul_assoc,rq] at e
  have decomp : H + Complex.I • K = (2:ℂ) • U := by
    unfold H K
    rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul,two_smul]
    abel
  refine ⟨Q, (1/2:ℂ)*(r+Complex.I*s), hq,pq,?_,?_⟩
  · have e := congrArg (fun T : Gate => T * Q) decomp
    change (H + Complex.I • K) * Q = ((2:ℂ) • U) * Q at e
    rw [Matrix.add_mul,Matrix.smul_mul Complex.I K Q,Matrix.smul_mul (2:ℂ) U Q,hq',eq,smul_smul,← add_smul] at e
    rw [MulAction.mul_smul,e,smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul]
  · intro S sp su
    exact cq S (cr S sp (ck S su).1) (ck S su).2

theorem common_vector {P A B : Gate} (hp : Face P)
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (pa : P*A = A*P) (pb : P*B = B*P) (ab : A*B = B*A) :
    ∃ v : Column, ∃ r s : ℂ, vᴴ*v=1 ∧ P*v=v ∧ A*v=r • v ∧ B*v=s • v := by
  obtain ⟨R,r,hr,pr,ar,cr⟩ := refine_unitary hp ha pa
  obtain ⟨Q,s,hq,rq,bq,_⟩ := refine_unitary hr hb (cr B pb ab)
  obtain ⟨v,hv,qv⟩ := projector_vector hq.projector hq.nonzero
  have rv : R*v=v := by
    have e : R*Q*v=v := by rw [rq,qv]
    rwa [Matrix.mul_assoc,qv] at e
  refine ⟨v,r,s,hv,?_,?_,?_⟩
  · have e : P*R*v=v := by rw [pr,rv]
    rwa [Matrix.mul_assoc,rv] at e
  · have e : A*R*v=r • v := by rw [ar,Matrix.smul_mul,rv]
    rwa [Matrix.mul_assoc,rv] at e
  · have e : B*Q*v=s • v := by rw [bq,Matrix.smul_mul,qv]
    rwa [Matrix.mul_assoc,qv] at e

end
#print axioms common_vector
end LOCC.QuquartTree
