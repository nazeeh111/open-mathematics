import Coordinates
import Chart

/-!
Put t = sign b. On the orthogonal complement of the signed plane,
D inverts tI − R_U. Its transpose is tI − D. The identities below
control the moving-plane coordinates of the two projected equations.
-/

namespace LOCC.Six
open Complex Matrix LOCC.NodeWinding LOCC.Transfer LOCC.QuquartTree
noncomputable section

def Plane.rotate (P : Plane) : End where
  toFun x := P.rot x
  map_add' x y := by simp [Plane.rot,mul_add]
  map_smul' a x := by
    change P.lift (I * P.coord (a • x)) = a • P.lift (I * P.coord x)
    rw [map_smul,mul_smul_comm,map_smul]

namespace Chart
variable {U : Gate} (G : Chart U)

def κ (b : Bool) : ℝ := G.s / (2*(1-sign b * G.u))

def D (b : Bool) : End :=
  (sign b / 2) • LinearMap.id + G.κ b • G.moving.rotate

def Dt (b : Bool) : End :=
  (sign b / 2) • LinearMap.id - G.κ b • G.moving.rotate

theorem D_eq (b : Bool) (x : V) :
    G.D b x = (sign b / 2) • x + G.κ b • G.moving.rot x := rfl

theorem Dt_eq (b : Bool) (x : V) :
    G.Dt b x = (sign b / 2) • x - G.κ b • G.moving.rot x := rfl

theorem Dt_sum (b : Bool) (x : V) :
    G.Dt b x = sign b • x - G.D b x := by
  rw [G.Dt_eq,G.D_eq]
  module

theorem dual_D (b : Bool) (x y : V) : dot (G.D b x) y = dot x (G.Dt b y) := by
  rw [G.D_eq,G.Dt_eq,dot_add,dot_sub',dot_smul,dot_smul,dot_smul',dot_smul',
    G.moving.rot_skew]; ring

theorem denom_pos (hs : G.s ≠ 0) (b : Bool) : 0 < 1-sign b*G.u := by
  have circle := G.circle
  have sq := sq_pos_of_ne_zero hs
  cases b
  · change 0 < 1-(-1)*G.u
    nlinarith only [circle,sq,sq_nonneg (1+G.u)]
  · change 0 < 1-1*G.u
    nlinarith only [circle,sq,sq_nonneg (1-G.u)]

theorem κ_pos (hs : G.s ≠ 0) (b : Bool) : 0 < G.κ b :=
  div_pos (G.simple hs) (mul_pos zero_lt_two (G.denom_pos hs b))

theorem D_signed (b c : Bool) (x : V) :
    (G.signed c).coord (G.D b x) = (sign b/2) • (G.signed c).coord x := by
  rw [G.D_eq,map_add,map_smul,map_smul,Plane.rot,G.cross_reverse,smul_zero,add_zero]

theorem D_moving (b : Bool) (x : V) :
    G.moving.coord (G.D b x) =
      (((sign b/2:ℝ):ℂ)+(G.κ b:ℂ)*I) * G.moving.coord x := by
  rw [G.D_eq,map_add,map_smul,map_smul,Plane.rot,Plane.project,add_mul,mul_assoc,
    Complex.real_smul,Complex.real_smul]

theorem inverse_scalar (hs : G.s ≠ 0) (b : Bool) :
    (((sign b/2:ℝ):ℂ)+(G.κ b:ℂ)*I) * ((sign b:ℂ)-G.θ) = 1 := by
  have den := (G.denom_pos hs b).ne'
  have eq : 2*(1-sign b*G.u)*G.κ b = G.s := by
    unfold κ
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero den)]
  have first : sign b * (sign b-G.u) = 1-sign b*G.u := by rw [mul_sub,sign_mul]
  have second : 2*G.κ b * (sign b-G.u) = sign b*G.s := by
    calc
      _ = sign b*(2*(1-sign b*G.u)*G.κ b) := by
        rw [← first]
        calc
          _ = (sign b*sign b)*(2*G.κ b*(sign b-G.u)) := by rw [sign_mul,one_mul]
          _ = _ := by ring
      _ = _ := by rw [eq]
  have third : 2*G.κ b*G.s = 1+sign b*G.u := by
    apply mul_left_cancel₀ den
    calc
      _ = 2*(1-sign b*G.u)*G.κ b*G.s := by ring
      _ = _ := by
        rw [eq]
        nlinarith only [G.circle,congrArg (fun v : ℝ => v * G.u^2) (sign_sq b)]
  simp only [Chart.u,Chart.s] at first second third
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  · nlinarith only [first,third]
  · nlinarith only [second]

theorem D_inverse (hs : G.s ≠ 0) (b : Bool) (x : V) :
    G.D b (sign b • x - act U x) = x - (G.signed b).proj x := by
  apply G.ext_signed b
  · rw [G.D_signed,map_sub,map_smul,G.coord_signed,sub_self,smul_zero,
      map_sub,Plane.proj,Plane.project,sub_self]
  · rw [G.D_signed,map_sub,map_smul,G.coord_signed,sign_not,map_sub,Plane.proj,
      G.cross_signed,sub_zero,← sub_smul,smul_smul]
    have eq : sign b/2*(sign b - -sign b) = 1 := by nlinarith only [sign_sq b]
    rw [eq,one_smul]
  · rw [G.D_moving,map_sub,map_smul,G.coord_moving,Complex.real_smul,
      ← sub_mul,← mul_assoc,G.inverse_scalar hs,one_mul,map_sub,Plane.proj,
      G.cross_moving,sub_zero]

theorem D_unique (hs : G.s ≠ 0) (b : Bool) {x : V}
    (h : (G.signed b).coord x = 0) (e : sign b • x - act U x = 0) : x = 0 := by
  have k := G.D_inverse hs b x
  rw [e,map_zero,Plane.proj,h,map_zero,sub_zero] at k
  exact k.symm

theorem D_pair (hs : G.s ≠ 0) (b : Bool) {h k x : V}
    (eq : k-sign b • h = sign b • x - act U x) :
    G.D b k = sign b • G.D b h + x - (G.signed b).proj x ∧
    G.Dt b h = sign b • G.Dt b k + act U x - sign b • (G.signed b).proj x := by
  have e := G.D_inverse hs b x
  rw [← eq,map_sub,map_smul] at e
  constructor
  · rw [sub_eq_iff_eq_add.mp e]; abel
  · rw [G.Dt_sum,G.Dt_sum,sub_eq_iff_eq_add.mp e,
      show k = sign b • x - act U x + sign b • h from sub_eq_iff_eq_add.mp eq]
    simp only [smul_sub,smul_add,smul_smul,sign_mul,one_smul]
    abel

def omega (b : Bool) (P : Plane) : ℝ :=
  G.κ b * (P.coord (G.moving.rot (P.lift 1))).im

theorem rotated (P : Plane) (z : ℂ) :
    P.coord (G.moving.rot (P.lift z)) =
      (P.coord (G.moving.rot (P.lift 1))).im • (I*z) := by
  let T : PairMap := P.coord.comp (G.moving.rotate.comp P.lift)
  apply skew_pair_map (L := T) _ z
  intro u
  change ip (P.coord (G.moving.rot (P.lift u))) u = 0
  rw [ip_comm,← P.dual,dot_comm,G.moving.rot_self]

theorem D_restrict (b : Bool) (P : Plane) (z : ℂ) :
    P.coord (G.D b (P.lift z)) =
      (sign b/2) • z + G.omega b P • (I*z) := by
  rw [G.D_eq,map_add,map_smul,map_smul,P.project,G.rotated,smul_smul,omega]

theorem Dt_restrict (b : Bool) (P : Plane) (z : ℂ) :
    P.coord (G.Dt b (P.lift z)) =
      (sign b/2) • z - G.omega b P • (I*z) := by
  rw [G.Dt_eq,map_sub,map_smul,map_smul,P.project,G.rotated,smul_smul,omega]

end Chart
end
#print axioms Chart.D_inverse
#print axioms Chart.D_restrict
end LOCC.Six
