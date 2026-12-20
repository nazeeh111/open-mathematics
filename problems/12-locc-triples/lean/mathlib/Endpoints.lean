import Compression

/-!
An endpoint eigenvector supplies a common signed axis. The dimension
count below chooses a perpendicular direction meeting both extra projection
conditions. A related kernel argument excludes scalar compression.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
open scoped Matrix
noncomputable section

theorem Plane.proj_coord_zero (P : Plane) (x : V) (h : P.coord x = 0) :
    P.proj x = 0 := by rw [Plane.proj,h,map_zero]

theorem Plane.orthogonal {P : Plane} {x y : V} (h : P.proj x = x) (z : P.coord y = 0) :
    dot x y = 0 := by
  conv_lhs => lhs; rw [← h]
  rw [Plane.proj,P.dual,z]
  simp [ip]

theorem Plane.coord_from_area {P : Plane} {x y : V}
    (hx : P.proj x = x) (unit : dot x x = 1)
    (orth : dot x y = 0) (area : P.area x y = 0) : P.coord y = 0 := by
  have nz : P.coord x ≠ 0 := by
    intro h
    have zero := hx.symm.trans (Plane.proj_coord_zero P x h)
    rw [zero,dot_zero] at unit
    exact zero_ne_one unit
  apply ip_two_zero nz _ area
  rw [← P.dual]
  exact (congrArg (fun a => dot a y) hx).trans orth

theorem Plane.proj_from_all {P Q : Plane}
    (contains : ∀ z, Q.proj (P.lift z) = P.lift z)
    {y : V} (z : Q.coord y = 0) : P.coord y = 0 := by
  apply (ip_eq_zero _).mp
  rw [← P.dual]
  exact Plane.orthogonal (contains _) z

theorem Plane.proj_equal {P : Plane} {z : ℂ} : P.proj (P.lift z) = P.lift z := by
  rw [Plane.proj,P.project]

theorem Plane.area_functional (P : Plane) (x y : V) :
    functional (P.rot x) y = P.area x y := by
  change dot y (P.rot x) = _
  rw [dot_comm,Plane.rot,P.dual,Plane.area]

theorem Chart.eigen_proj {U : Gate} (G : Chart U) (gs : G.s ≠ 0)
    (b : Bool) {w : V} (e : act Uᴴ w = sign b • w) : (G.signed b).proj w = w := by
  have f : sign b • w - act U w = 0 := by
    have eq := act_adjoint' G.unit w
    rw [e,map_smul] at eq
    have t : sign b • w = act U w := calc
      _ = sign b • (sign b • act U w) := by rw [eq]
      _ = _ := by rw [smul_smul,sign_mul,one_smul]
    exact sub_eq_zero.mpr t
  have d := G.D_inverse gs b w
  rw [f,map_zero] at d
  exact (sub_eq_zero.mp d.symm).symm

theorem Chart.endpoint_moving {U : Gate} (G : Chart U) (b : Bool) {z : V}
    (hz : (G.signed b).coord z = 0) :
    let h := -z-sign b • act U z
    G.moving.proj h = h := by
  dsimp only
  apply G.ext_signed b
  · rw [Plane.proj,G.cross_reverse,map_sub,map_neg,map_smul,G.coord_signed,hz]
    simp
  · rw [Plane.proj,G.cross_reverse,map_sub,map_neg,map_smul,G.coord_signed,
      sign_not,smul_smul,mul_neg,sign_mul,neg_one_smul,sub_self]
  · rw [Plane.proj,G.moving.project]

theorem Chart.endpoint_zero {U : Gate} (G : Chart U) (b : Bool) {z : V}
    (signed : (G.signed b).coord z = 0) (moving : G.moving.coord z = 0) :
    -z-sign b • act U z = 0 := by
  have h := G.endpoint_moving b signed
  rw [← h,Plane.proj,map_sub,map_neg,map_smul,G.coord_moving,moving]
  simp

variable {W S : Gate} (G : Chart W) (H : Chart S) (K : Chart (S*Wᴴ))

include G H in
theorem endpoint_third (b : Bool) {w : V} {r : ℝ} (ew : act W w = sign b • w)
    (es : act Sᴴ w = r • w) :
    act (S*Wᴴ)ᴴ w = (sign b*r) • w := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    act_mul G.unit H.unit.adjoint,es,map_smul,ew,smul_smul,mul_comm]

theorem endpoint_sign (b c : Bool) : ∃ d, sign d = sign b * sign c := by
  obtain ⟨d,e⟩ := sign_all (show (sign b*sign c)^2=1 by
    rw [mul_pow,sign_sq,sign_sq,one_mul])
  exact ⟨d,e.symm⟩

theorem endpoint_free (b c d : Bool) {w : V}
    (norm : dot w w = 1) (ew : (G.signed b).proj w = w)
    (es : (H.signed c).proj w = w) (er : (K.signed d).proj w = w) :
    ∃ z, dot z z = 1 ∧ (G.signed b).coord z = 0 ∧
      (H.signed c).coord z = 0 ∧ (K.signed d).coord (act W z) = 0 := by
  let φ := functional ((H.signed c).rot w)
  let ψ := (functional ((K.signed d).rot w)).comp (act W)
  obtain ⟨z,hz,eq⟩ := unit_kernel ((G.signed b).coord.prod (φ.prod ψ))
    (by simp [Module.finrank_prod,Complex.finrank_real_complex])
  change ((G.signed b).coord z,φ z,ψ z)=(0,0,0) at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨p,q,r⟩ := eq
  have zz := Plane.orthogonal ew p
  have tz : dot w (act W z)=0 := by
    have zero : (G.signed b).coord (act W z) = 0 := by
      rw [G.coord_signed,p,smul_zero]
    exact Plane.orthogonal ew zero
  exact ⟨z,hz,p,Plane.coord_from_area es norm zz
    (((H.signed c).area_functional w z).symm.trans q),
    Plane.coord_from_area er norm tz
      (((K.signed d).area_functional w (act W z)).symm.trans r)⟩

theorem no_scalar (b : Bool) (gs : G.s ≠ 0) (hs : H.s ≠ 0) (ks : K.s ≠ 0)
    (orientation : sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0) :
    Nonscalar (coordMatrix (G.A (S := S) b)) := by
  by_contra scalar
  obtain ⟨r,eq⟩ := coord_scalar scalar
  have rsq := scalar_endpoint G H K b gs hs orientation eq
  obtain ⟨c,rfl⟩ := sign_all rsq
  obtain ⟨d,rd⟩ := endpoint_sign b c
  have se (u : ℂ) : act Sᴴ ((G.signed b).lift u) = sign c • (G.signed b).lift u :=
    eigen_at_endpoint G H b (eq u) rsq
  have inside (u : ℂ) :
      (H.signed c).proj ((G.signed b).lift u) = (G.signed b).lift u :=
    H.eigen_proj hs c (se u)
  let w := (G.signed b).lift 1
  have hw : dot w w = 1 := by unfold w; rw [Plane.isometry]; simp [ip]
  have rw' : (K.signed d).proj w = w := by
    apply K.eigen_proj ks d
    rw [rd]
    exact endpoint_third G H b (G.signed_eigen b 1) (se 1)
  let ψ := (functional ((K.signed d).rot w)).comp (act W)
  obtain ⟨z,hz,f⟩ := unit_kernel ((H.signed c).coord.prod (H.moving.coord.prod ψ))
    (by simp [Module.finrank_prod,Complex.finrank_real_complex])
  change ((H.signed c).coord z,H.moving.coord z,ψ z)=(0,0,0) at f
  simp only [Prod.mk.injEq] at f
  obtain ⟨sz,mz,az⟩ := f
  have ez := Plane.proj_from_all inside sz
  have tz : dot w (act W z)=0 := by
    have zero : (G.signed b).coord (act W z) = 0 := by
      rw [G.coord_signed,ez,smul_zero]
    exact Plane.orthogonal Plane.proj_equal zero
  have kz := Plane.coord_from_area rw' hw tz
    (((K.signed d).area_functional w (act W z)).symm.trans az)
  let k := -act W z-sign d • act (S*Wᴴ) (act W z)
  have mk : K.moving.lift (K.moving.coord k)=k := K.endpoint_moving d kz
  have eqk : k = sign b • z - act W z := by
    have h := H.endpoint_zero c sz mz
    have t : sign c • act S z = -z := (sub_eq_zero.mp h).symm
    unfold k
    rw [rd,act_mul H.unit G.unit.adjoint,act_adjoint G.unit,mul_smul,t,smul_neg]
    abel
  have inverse : G.D b k = z := by
    rw [eqk,G.D_inverse gs,Plane.proj_coord_zero _ _ ez,sub_zero]
  have ck : K.moving.coord k = 0 := by
    apply transfer_injective G H K b orientation
    change H.moving.coord (G.D b (K.moving.lift (K.moving.coord k))) = 0
    rw [mk,inverse,mz]
  rw [ck,map_zero] at mk
  rw [← mk,map_zero] at inverse
  rw [← inverse,dot_zero] at hz
  exact zero_ne_one hz

end
#print axioms endpoint_free
#print axioms no_scalar
end LOCC.Six
