import HodgeAction
import RelativeSpectrum

namespace LOCC.Six
open Matrix Complex LOCC.QuquartTree
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]

theorem sign_mul (b : Bool) : sign b * sign b = 1 := by rw [← pow_two,sign_sq]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

theorem sign_all {r : ℝ} (h : r^2=1) : ∃ b, r = sign b := by
  rcases sq_eq_one_iff.mp h with p | p
  · exact ⟨true,p⟩
  · exact ⟨false,p⟩

def baseP : Plane where
  lift := {toFun := fun x => (x,0,0), map_add' := by intros; simp,
             map_smul' := by intros; simp}
  coord := {toFun := fun x => x.1, map_add' := by intros; rfl,
             map_smul' := by intros; rfl}
  project _ := rfl
  dual _ _ := by simp [dot,ip]

def baseM : Plane where
  lift := {toFun := fun x => (0,x,0), map_add' := by intros; simp,
             map_smul' := by intros; simp}
  coord := {toFun := fun x => x.2.1, map_add' := by intros; rfl,
             map_smul' := by intros; rfl}
  project _ := rfl
  dual _ _ := by simp [dot,ip]

def baseN : Plane where
  lift := {toFun := fun x => (0,0,x), map_add' := by intros; simp,
             map_smul' := by intros; simp}
  coord := {toFun := fun x => x.2.2, map_add' := by intros; rfl,
             map_smul' := by intros; rfl}
  project _ := rfl
  dual _ _ := by simp [dot,ip]

def Plane.map (P : Plane) {U : Gate} (unit : Special U) : Plane where
  lift := (act U).comp P.lift
  coord := P.coord.comp (act Uᴴ)
  project a := by simp only [LinearMap.comp_apply,act_adjoint unit,P.project]
  dual a x := by simp only [LinearMap.comp_apply,act_dual unit,P.dual]

def Plane.proj (P : Plane) (x : V) := P.lift (P.coord x)

def Plane.area (P : Plane) (x y : V) := ip (I*P.coord x) (P.coord y)

theorem area_scale_right (P : Plane) (x y : V) (r : ℝ)
    (dep : P.coord y = r • P.coord x) : P.area x y = 0 := by
  have e := ip_J (P.coord x) (P.coord x)
  rw [ip_comm (P.coord x)] at e
  have z : ip (I*P.coord x) (P.coord x) = 0 := by linarith only [e]
  rw [Plane.area,dep,ip_comm,ip_smul,ip_comm (P.coord x),z,mul_zero]

structure Chart (U : Gate) where
  unit : Special U
  frame : Gate
  special : Special frame
  a : ℂ
  phase : star a * a = 1
  positive : 0 ≤ (-(a^2)).im
  diagonalization : U = frame * diagonal (spectrumFour a) * frameᴴ

theorem chart_exists {U : Gate} (u : Special U) (tr : trace U = 0) : Nonempty (Chart U) := by
  obtain ⟨W,a,unit,phase,diag⟩ := special_diagonal u tr
  by_cases pos : 0 ≤ (-(a^2)).im
  · exact ⟨⟨u,W,unit,a,phase,pos,diag⟩⟩
  let e : Equiv.Perm First := Equiv.ofBijective (![1,0,3,2] : First → First) (by decide)
  let X := W.submatrix id e
  have ux : Xᴴ * X = 1 := by
    unfold X
    rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,
      unit.1,submatrix_one_equiv]
  have reorder : spectrumFour a ∘ e = spectrumFour (star a) := by
    funext i
    rcases four i with rfl | rfl | rfl | rfl <;> simp [e,spectrumFour]
  have xdiag : U = X * diagonal (spectrumFour (star a)) * Xᴴ := by
    unfold X
    rw [← reorder,← submatrix_diagonal_equiv,conjTranspose_submatrix,
      submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id,← diag]
  obtain ⟨c,hc,uc⟩ := special_phase ux
  refine ⟨⟨u,_,uc,star a,by rw [star_star,mul_comm,phase],?_,?_⟩⟩
  · rw [← star_pow,← star_neg,Complex.star_def,conj_im]
    exact neg_nonneg.mpr (le_of_not_ge pos)
  · rw [conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,mul_comm c (star c),hc,one_smul,← xdiag]

namespace Chart
variable {U : Gate} (D : Chart U)

def moving : Plane := baseM.map D.special
def signed (b : Bool) : Plane := if b then baseP.map D.special else baseN.map D.special
def θ : ℂ := -(D.a^2)
def u : ℝ := D.θ.re
def s : ℝ := D.θ.im

theorem θ_unit : star D.θ * D.θ = 1 := by
  unfold θ
  rw [star_neg,neg_mul_neg,star_pow,← mul_pow,D.phase,one_pow]

theorem circle : D.u^2 + D.s^2 = 1 := by
  have eq := congrArg Complex.re D.θ_unit
  simp only [Complex.star_def,Complex.mul_re,conj_re,conj_im,one_re] at eq
  unfold u s
  nlinarith only [eq]

theorem simple (h : D.s ≠ 0) : 0 < D.s := lt_of_le_of_ne D.positive h.symm

theorem diagonal_special : Special (diagonal (spectrumFour D.a)) := by
  have e : D.frameᴴ * U * D.frame = diagonal (spectrumFour D.a) := by
    calc
      _ = D.frameᴴ * (D.frame * diagonal (spectrumFour D.a) * D.frameᴴ) * D.frame :=
        congrArg (fun M => D.frameᴴ * M * D.frame) D.diagonalization
      _ = _ := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.special.1,Matrix.one_mul,
          Matrix.mul_assoc,D.special.1,Matrix.mul_one]
  rw [← e]
  exact (D.special.adjoint.mul D.unit).mul D.special

theorem diagonal_action (x : V) :
    act (diagonal (spectrumFour D.a)) x = (x.1,D.θ*x.2.1,-x.2.2) := by
  change unskew (diagonal _ * J x * (diagonal _)ᵀ) = _
  rw [diagonal_transpose]
  have e : D.a * star D.a = 1 := by rw [mul_comm,D.phase]
  unfold unskew
  simp only [mul_diagonal,diagonal_mul]
  have t (z : ℂ) : D.a*z*star D.a=z := by rw [mul_right_comm,e,one_mul]
  change (D.a*x.1*star D.a,D.a*x.2.1*(-D.a),D.a*x.2.2*(-star D.a)) =
    (x.1,-(D.a^2)*x.2.1,-x.2.2)
  simp only [mul_neg,t,Prod.mk.injEq,true_and,and_true]
  ring

theorem coords (x : V) :
    act D.frameᴴ (act U x) =
      ((act D.frameᴴ x).1,D.θ*(act D.frameᴴ x).2.1,-(act D.frameᴴ x).2.2) := by
  calc
    _ = act D.frameᴴ (act (D.frame * diagonal (spectrumFour D.a) * D.frameᴴ) x) :=
      congrArg (fun M => act D.frameᴴ (act M x)) D.diagonalization
    _ = _ := by
      rw [act_mul (D.special.mul D.diagonal_special) D.special.adjoint,
        act_mul D.special D.diagonal_special,act_adjoint D.special,D.diagonal_action]

theorem coord_signed (b : Bool) (x : V) :
    (D.signed b).coord (act U x) = sign b • (D.signed b).coord x := by
  cases b
  · change (act D.frameᴴ (act U x)).2.2 = (-1:ℝ) • (act D.frameᴴ x).2.2
    rw [D.coords,neg_one_smul]
  · change (act D.frameᴴ (act U x)).1 = (1:ℝ) • (act D.frameᴴ x).1
    rw [D.coords,one_smul]

theorem coord_moving (x : V) :
    D.moving.coord (act U x) = D.θ * D.moving.coord x := by
  change (act D.frameᴴ (act U x)).2.1 = _
  rw [D.coords]
  rfl

theorem coord_signed_adj (b : Bool) (x : V) :
    (D.signed b).coord (act Uᴴ x) = sign b • (D.signed b).coord x := by
  have eq := D.coord_signed b (act Uᴴ x)
  rw [act_adjoint' D.unit] at eq
  rw [eq,smul_smul,sign_mul,one_smul]

theorem coord_moving_adj (x : V) :
    D.moving.coord (act Uᴴ x) = star D.θ * D.moving.coord x := by
  have eq := D.coord_moving (act Uᴴ x)
  rw [act_adjoint' D.unit] at eq
  rw [eq,← mul_assoc,D.θ_unit,one_mul]

theorem ext {x y : V}
    (p : (D.signed true).coord x = (D.signed true).coord y)
    (n : (D.signed false).coord x = (D.signed false).coord y)
    (m : D.moving.coord x = D.moving.coord y) : x = y := by
  have e : act D.frameᴴ x = act D.frameᴴ y := Prod.ext p (Prod.ext m n)
  exact (act_adjoint' D.special x).symm.trans
    ((congrArg (act D.frame) e).trans (act_adjoint' D.special y))

theorem ext_signed (b : Bool) {x y : V}
    (p : (D.signed b).coord x = (D.signed b).coord y)
    (n : (D.signed (!b)).coord x = (D.signed (!b)).coord y)
    (m : D.moving.coord x = D.moving.coord y) : x = y := by
  cases b
  · exact D.ext n p m
  · exact D.ext p n m

@[simp] theorem cross_signed (b : Bool) (z : ℂ) :
    (D.signed (!b)).coord ((D.signed b).lift z) = 0 := by
  cases b <;> simp [signed,Plane.map,baseP,baseN,act_adjoint D.special]

@[simp] theorem cross_moving (b : Bool) (z : ℂ) :
    D.moving.coord ((D.signed b).lift z) = 0 := by
  cases b <;> simp [signed,moving,Plane.map,baseP,baseN,baseM,act_adjoint D.special]

@[simp] theorem cross_reverse (b : Bool) (z : ℂ) :
    (D.signed b).coord (D.moving.lift z) = 0 := by
  cases b <;> simp [signed,moving,Plane.map,baseP,baseN,baseM,act_adjoint D.special]

theorem signed_eigen (b : Bool) (z : ℂ) :
    act U ((D.signed b).lift z) = sign b • (D.signed b).lift z := by
  apply D.ext_signed b <;>
    simp only [D.coord_signed,D.coord_moving,map_smul,Plane.project,D.cross_signed,
      D.cross_moving,mul_zero,smul_zero]

theorem signed_eigen_adj (b : Bool) (z : ℂ) :
    act Uᴴ ((D.signed b).lift z) = sign b • (D.signed b).lift z := by
  apply D.ext_signed b <;>
    simp only [D.coord_signed_adj,D.coord_moving_adj,map_smul,Plane.project,D.cross_signed,
      D.cross_moving,mul_zero,smul_zero]

theorem skew_action (x : V) :
    act U x - act Uᴴ x = (2*D.s) • D.moving.rot x := by
  apply D.ext
  · simp [D.coord_signed,D.coord_signed_adj,Plane.rot]
  · simp [D.coord_signed,D.coord_signed_adj,Plane.rot]
  · rw [map_sub,D.coord_moving,D.coord_moving_adj,map_smul,Plane.rot,Plane.project,
      ← sub_mul,Complex.real_smul]
    have e : D.θ - star D.θ = ((2*D.s:ℝ):ℂ)*I := by
      apply Complex.ext <;> simp [s]
      ring
    rw [e,mul_assoc]

end Chart
end
#print axioms Chart.skew_action
end LOCC.Six
