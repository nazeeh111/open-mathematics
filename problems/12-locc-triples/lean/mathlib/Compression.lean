import AxisTransfer

/-!
For the selected signed plane, the skew restriction is injective or the
compression is symmetric. A scalar compression can occur only at an
endpoint of the interval of contractions.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
open scoped Matrix
noncomputable section

theorem kernel_if_not_injective {L : PairMap} (fail : ¬ Function.Injective L) :
    ∃ x, x ≠ 0 ∧ L x = 0 := by
  by_contra! h
  apply fail
  intro x y e
  exact sub_eq_zero.mp (by
    by_contra ne
    exact h (x-y) ne (by rw [map_sub,e,sub_self]))

theorem skew_kernel_symmetry {L : PairMap} {x : ℂ} (nx : x ≠ 0)
    (skew : ∀ y, ip x (L y) - ip y (L x) = 0) :
    (coordMatrix L).b = (coordMatrix L).c := by
  have h₀ := skew 1
  have h₁ := skew I
  have ex := apply_coords L x
  rw [ex] at h₀ h₁
  simp [ip] at h₀ h₁
  change (L I).re = (L 1).im
  by_contra bad
  have nz := sub_ne_zero.mpr bad
  apply nx
  apply Complex.ext
  · change x.re = 0
    exact (mul_eq_zero.mp (show ((L I).re-(L 1).im)*x.re = 0 by
      nlinarith only [h₁])).resolve_left nz
  · change x.im = 0
    exact (mul_eq_zero.mp (show ((L I).re-(L 1).im)*x.im = 0 by
      nlinarith only [h₀])).resolve_left nz

variable {W S : Gate} (G : Chart W) (H : Chart S) (K : Chart (S * Wᴴ)) (b : Bool)

theorem compression_option :
    Function.Injective (mv (coordMatrix (G.B H b))) ∨
      (coordMatrix (G.A (S := S) b)).b = (coordMatrix (G.A (S := S) b)).c := by
  by_cases inj : Function.Injective (G.B H b)
  · exact Or.inl (coord_injective inj)
  obtain ⟨x,nx,hx⟩ := kernel_if_not_injective inj
  right
  apply skew_kernel_symmetry nx
  intro y
  rw [← G.compression_skew H,← G.B_lift H,hx,map_zero,zero_dot]

theorem scalar_has_kernel {r : ℝ} (scalar : ∀ x, G.A (S := S) b x = r • x) :
    ∃ e, e ≠ 0 ∧ G.B H b e = 0 := by
  apply kernel_if_not_injective
  intro inj
  let T : PairMap := H.moving.coord.comp (G.signed b).lift
  have injT : Function.Injective T := by
    intro x y h
    apply inj
    rw [G.B_value H,G.B_value H]
    change H.moving.coord ((G.signed b).lift x) =
      H.moving.coord ((G.signed b).lift y) at h
    rw [h]
  obtain ⟨y,hy⟩ := pair_surj injT (G.B H b 1)
  change H.moving.coord ((G.signed b).lift y) = G.B H b 1 at hy
  have eq := G.compression_skew H b 1 y
  rw [← G.B_lift,H.moving.dual,hy,scalar,scalar,ip_comm 1,ip_smul,
    ip_comm y (r • (1 : ℂ)),ip_smul,ip_comm 1,sub_self] at eq
  have zero := (ip_eq_zero _).mp eq
  exact one_ne_zero (inj (zero.trans (map_zero _).symm))

theorem transfer_injective
    (orientation : sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0)
    {k : ℂ} (zero : transfer G H.moving K.moving b k = 0) : k = 0 := by
  by_contra ne
  have nz : det (coordMatrix (transfer G H.moving K.moving b)) ≠ 0 := by
    intro z
    rw [z,mul_zero] at orientation
    exact (lt_irrefl _ orientation)
  have bad := mv_nonzero nz (point_nz.mpr ne)
  rw [coord_mv,zero] at bad
  exact point_nz.mp bad rfl

theorem eigen_projection {r : ℝ} {x : ℂ} (e : G.A (S := S) b x = r • x) :
    (G.signed b).proj (act Sᴴ ((G.signed b).lift x)) = r • (G.signed b).lift x := by
  rw [← G.A_lift,e,map_smul]

theorem eigen_overlap {r : ℝ} {x : ℂ} (e : G.A (S := S) b x = r • x) :
    let w := (G.signed b).lift x
    dot w (act Sᴴ w) = r * dot w w := by
  dsimp only
  rw [Plane.dual,Plane.isometry]
  change ip x (G.A (S := S) b x) = _
  rw [e,ip_comm,ip_smul]

include H in
theorem eigen_distance {r : ℝ} {x : ℂ} (e : G.A (S := S) b x = r • x) :
    let w := (G.signed b).lift x
    dot (act Sᴴ w - r • w) (act Sᴴ w - r • w) = (1-r^2)*dot w w := by
  let w := (G.signed b).lift x
  change dot (act Sᴴ w - r • w) (act Sᴴ w - r • w) = _
  rw [dot_sub,dot_sub',dot_sub',dot_smul',dot_smul,dot_smul,dot_smul',
    act_isometry H.unit.adjoint,dot_comm (act Sᴴ w) w,eigen_overlap G b e]
  ring

include H in
theorem eigen_at_endpoint {r : ℝ} {x : ℂ}
    (e : G.A (S := S) b x = r • x) (endpt : r^2 = 1) :
    act Sᴴ ((G.signed b).lift x) = r • (G.signed b).lift x := by
  have eq := eigen_distance G H b e
  dsimp only at eq
  rw [endpt,sub_self,zero_mul] at eq
  exact sub_eq_zero.mp ((dot_zero_iff _).mp eq)

theorem scalar_endpoint (gs : G.s ≠ 0) (hs : H.s ≠ 0)
    (orientation : sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0)
    {r : ℝ} (scalar : ∀ x, G.A (S := S) b x = r • x) : r^2 = 1 := by
  obtain ⟨x,nx,hx⟩ := scalar_has_kernel G H b scalar
  have cx : G.B K b x = 0 := by
    apply transfer_injective G H K b orientation
    rw [first_transfer G H K b gs hs,scalar,map_add,map_smul,map_smul,map_smul,
      hx,smul_zero,smul_zero,smul_zero,add_zero,mul_zero]
  have eq := (G.D_pair gs b (G.difference H K b x)).1
  rw [hx,cx,map_zero,map_zero,map_zero,map_zero,smul_zero,zero_add,
    eigen_projection G b (scalar x)] at eq
  have y := sub_eq_zero.mp eq.symm
  have h := act_isometry H.unit.adjoint ((G.signed b).lift x) ((G.signed b).lift x)
  rw [y,dot_smul,dot_smul',← mul_assoc,← pow_two,Plane.isometry] at h
  exact mul_right_cancel₀ (mt (ip_eq_zero x).mp nx) (h.trans (one_mul _).symm)

end
#print axioms compression_option
#print axioms scalar_endpoint
end LOCC.Six
