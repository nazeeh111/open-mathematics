import OneWay
import Chart

namespace LOCC.Six
open Matrix Complex LOCC.QuquartTree
noncomputable section

def opposed (X : Gate) (x : V) : Prop := X * J x + J x * Xᵀ = 0

theorem opposed_add {X : Gate} {x y : V} (hx : opposed X x) (hy : opposed X y) :
    opposed X (x+y) := by
  unfold opposed at *
  rw [J_add,Matrix.mul_add,Matrix.add_mul,add_add_add_comm,hx,hy,add_zero]

theorem opposed_scale {X : Gate} {x : V} (r : ℝ) (h : opposed X x) :
    opposed X (r • x) := by
  unfold opposed at *
  rw [J_smul,Matrix.mul_smul,Matrix.smul_mul,← smul_add,h,smul_zero]

theorem opposed_adjoint {X : Gate} {x : V} (unit : Xᴴ*X=1) (h : opposed X x) :
    opposed Xᴴ x := by
  have cancel : Xᵀ * (Xᴴ)ᵀ = 1 := by rw [← transpose_mul,unit,transpose_one]
  have eq : Xᴴ * (X*J x + J x*Xᵀ) * (Xᴴ)ᵀ = 0 := by
    rw [h,Matrix.mul_zero,Matrix.zero_mul]
  rw [Matrix.mul_add,← Matrix.mul_assoc Xᴴ X,unit,Matrix.one_mul,Matrix.add_mul,
    Matrix.mul_assoc Xᴴ (J x*Xᵀ),Matrix.mul_assoc (J x) Xᵀ,cancel,
    Matrix.mul_one,add_comm] at eq
  exact eq

theorem opposed_basis {X W : Gate} {x : V} (u : Special W) (h : opposed X x) :
    opposed (W * X * Wᴴ) (act W x) := by
  have cancel : Wᵀ * (Wᴴ)ᵀ = 1 := by rw [← transpose_mul,u.1,transpose_one]
  unfold opposed
  rw [action_J u,transpose_mul,transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W,u.1,Matrix.one_mul,
    ← Matrix.mul_assoc Wᵀ (Wᴴ)ᵀ,cancel,Matrix.one_mul,← Matrix.mul_add,
    ← Matrix.mul_assoc X,← Matrix.mul_assoc (J x) Xᵀ,← Matrix.add_mul,h,Matrix.zero_mul,Matrix.mul_zero]

private theorem base_moving_opposed (a z : ℂ) :
    opposed (diagonal (spectrumFour a)) (0,z,0) := by
  unfold opposed
  rw [diagonal_transpose]
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.add_apply,diagonal_mul,mul_diagonal,spectrumFour] <;>
    simp [J,skew] <;> ring

private theorem base_pos_opposed {a : ℂ} (h : star a = -a) (z : ℂ) :
    opposed (diagonal (spectrumFour a)) (z,0,0) := by
  unfold opposed
  rw [diagonal_transpose]
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.add_apply,diagonal_mul,mul_diagonal,spectrumFour,h] <;>
    simp [J,skew] <;> ring

private theorem base_neg_opposed {a : ℂ} (h : star a = a) (z : ℂ) :
    opposed (diagonal (spectrumFour a)) (0,0,z) := by
  unfold opposed
  rw [diagonal_transpose]
  apply Matrix.ext
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.add_apply,diagonal_mul,mul_diagonal,spectrumFour,h] <;>
    simp [J,skew] <;> ring

theorem Chart.opposed_moving {U : Gate} (D : Chart U) (z : ℂ) :
    opposed U (D.moving.lift z) := by
  have h := opposed_basis D.special (base_moving_opposed D.a z)
  rw [← D.diagonalization] at h
  exact h

theorem Chart.opposed_extra {U : Gate} (D : Chart U) (hs : D.s = 0) :
    ∃ b, ∀ z, opposed U ((D.signed b).lift z) := by
  have real : star D.θ = D.θ := by
    apply Complex.ext
    · simp
    · change D.θ.im = 0 at hs
      simp [hs]
  unfold Chart.θ at real
  rw [star_neg,star_pow,neg_inj] at real
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp real with h | h
  · refine ⟨false,fun z => ?_⟩
    have good := opposed_basis D.special (base_neg_opposed h z)
    rw [← D.diagonalization] at good
    exact good
  · refine ⟨true,fun z => ?_⟩
    have good := opposed_basis D.special (base_pos_opposed h z)
    rw [← D.diagonalization] at good
    exact good

def representatives (W S R : Gate) : Prop :=
  ∃ x y z : V, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ opposed W x ∧ opposed S y ∧ opposed R z ∧
    dot x y = 0 ∧ dot y z = 0 ∧ dot z x = 0

theorem representatives.cycle {W S R : Gate} (h : representatives W S R) :
    representatives S R W := by
  obtain ⟨x,y,z,a,b,c,d,e,f,g,h,k⟩ := h
  exact ⟨y,z,x,b,c,a,e,f,d,h,k,g⟩

theorem representatives.protocol {U : Input} (normal : normalized U)
    (h : representatives (U 1) (U 2) (U 2*(U 1)ᴴ)) : exactTree U := by
  obtain ⟨x,y,z,hx,hy,hz,ox,oy,oz,xy,yz,zx⟩ := h
  obtain ⟨a,_,na⟩ := dot_normalize hx
  obtain ⟨b,_,nb⟩ := dot_normalize hy
  obtain ⟨c,_,nc⟩ := dot_normalize hz
  have x₁ : PairForm (U 0) (U 1) (J (a • x)) := by
    refine ⟨J_transpose _,J_unit na,?_⟩
    rw [normal.2.1,conjTranspose_one,Matrix.mul_one]
    exact opposed_scale a ox
  have z₁ : PairForm (U 1) (U 2) (J (c • z)) :=
    ⟨J_transpose _,J_unit nc,opposed_scale c oz⟩
  have y₁ : PairForm (U 2) (U 0) (J (b • y)) := by
    refine ⟨J_transpose _,J_unit nb,?_⟩
    rw [normal.2.1,Matrix.one_mul]
    exact opposed_scale b (opposed_adjoint (normal.1.1 _) oy)
  apply one_way_of_forms normal.1 x₁ z₁ y₁ <;> apply J_perpendicular
  · rw [dot_smul,dot_smul',dot_comm,zx,mul_zero,mul_zero]
  · rw [dot_smul,dot_smul',dot_comm,yz,mul_zero,mul_zero]
  · rw [dot_smul,dot_smul',dot_comm,xy,mul_zero,mul_zero]

theorem repeated_representatives {W S R : Gate} (G : Chart W) (H : Chart S) (K : Chart R)
    (repeated : G.s = 0) : representatives W S R := by
  obtain ⟨b,extra⟩ := G.opposed_extra repeated
  let y := H.moving.lift 1
  have ny : y ≠ 0 := by
    intro e
    have eq : H.moving.coord y = 1 := H.moving.project 1
    rw [e,map_zero] at eq
    exact zero_ne_one eq
  obtain ⟨k,nk,hk⟩ := nonzero_kernel ((functional y).comp K.moving.lift)
    (by simp [Complex.finrank_real_complex])
  let z := K.moving.lift k
  have nz : z ≠ 0 := by
    intro e
    have eq : K.moving.coord z = k := K.moving.project k
    rw [e,map_zero] at eq
    exact nk eq.symm
  let L : (ℂ × ℂ) →ₗ[ℝ] V := G.moving.lift.coprod (G.signed b).lift
  obtain ⟨p,ne,hp⟩ := nonzero_kernel (((functional y).prod (functional z)).comp L)
    (by simp [Module.finrank_prod,Complex.finrank_real_complex])
  have nx : L p ≠ 0 := by
    intro hx
    change G.moving.lift p.1 + (G.signed b).lift p.2 = 0 at hx
    have a := congrArg G.moving.coord hx
    have d := congrArg (G.signed b).coord hx
    simp only [map_add,Plane.project,G.cross_moving,G.cross_reverse,add_zero,zero_add,
      map_zero] at a d
    exact ne (Prod.ext a d)
  change (dot (L p) y,dot (L p) z) = (0,0) at hp
  refine ⟨L p,y,z,nx,ny,nz,opposed_add (G.opposed_moving p.1) (extra p.2),
    H.opposed_moving 1,K.opposed_moving k,(Prod.mk.inj hp).1,?_,?_⟩
  · rw [dot_comm]; exact hk
  · rw [dot_comm]; exact (Prod.mk.inj hp).2

end
#print axioms repeated_representatives
#print axioms representatives.protocol
end LOCC.Six
