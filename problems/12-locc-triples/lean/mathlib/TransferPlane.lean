import NodeWinding

/-!
The two-dimensional transfer used in the direct proof.  Every coordinate is real.
All column coordinates are in oriented orthonormal bases.  The matrices Q and F
pair an H-coordinate on the left with a K-coordinate on the right.
-/

namespace LOCC.Transfer
open LOCC.NodeWinding

def mv (M : BilinearTwo) (x : Point) : Point :=
  (M.a*x.1 + M.b*x.2, M.c*x.1 + M.d*x.2)

def tr (M : BilinearTwo) : BilinearTwo := ⟨M.a, M.c, M.b, M.d⟩

def turn (x : Point) : Point := (-x.2,x.1)

def scale (c : ℝ) (x : Point) : Point := (c*x.1,c*x.2)

theorem turn_twice (x : Point) : turn (turn x) = scale (-1) x := by
  simp [turn, scale]

theorem mv_scale (M : BilinearTwo) (a : ℝ) (x : Point) :
    mv M (scale a x) = scale a (mv M x) := by
  simp only [mv,scale]
  congr 1 <;> ring

theorem turn_scale (a : ℝ) (x : Point) : turn (scale a x) = scale a (turn x) := by
  simp [turn, scale]

theorem scale_scale (a b : ℝ) (x : Point) :
    scale a (scale b x) = scale (a*b) x := by
  simp [scale, mul_assoc]

theorem same_scale {a b : ℝ} {x : Point} (hx : NonzeroPoint x)
    (eq : scale a x = scale b x) : a = b := by
  rcases hx with hx | hx
  · exact mul_right_cancel₀ hx (congrArg Prod.fst eq)
  · exact mul_right_cancel₀ hx (congrArg Prod.snd eq)

theorem turn_nonzero {x : Point} (hx : NonzeroPoint x) : NonzeroPoint (turn x) := by
  rcases hx with h | h
  · exact Or.inr h
  · exact Or.inl (neg_ne_zero.mpr h)

theorem transpose_turn (M : BilinearTwo) (x : Point) :
    mv (tr M) (turn (mv M x)) = scale (det M) (turn x) := by
  simp only [mv,tr,turn,scale,det]
  congr 1 <;> ring

theorem mv_nonzero {F : BilinearTwo} {y : Point} (hF : det F ≠ 0)
    (hy : NonzeroPoint y) : NonzeroPoint (mv F y) := by
  have comp := transpose_turn F y
  by_contra vanish
  unfold NonzeroPoint at vanish
  push_neg at vanish
  have z : mv F y = (0, 0) := Prod.ext vanish.1 vanish.2
  have eq : scale (det F) (turn y) = scale 0 (turn y) := by
    rw [← comp, z]
    simp [mv,turn,scale]
  exact hF (same_scale (turn_nonzero hy) eq)

/-- Pointwise form of the characteristic polynomial argument; also valid when
    the compression has an eigenvalue at one of the endpoints. -/
theorem transfer_product (F : BilinearTwo) (x y : Point) (a b : ℝ)
    (hy : NonzeroPoint y) (forward : mv F y = scale a (turn x))
    (backward : mv (tr F) x = scale b (turn y)) :
    a*b = -det F := by
  have eq := (transpose_turn F y).symm
  rw [forward, turn_scale, turn_twice, mv_scale, mv_scale, backward,
    scale_scale, scale_scale] at eq
  have h := same_scale (turn_nonzero hy) eq
  nlinarith only [h]

/-- A strict signed-determinant inequality forces opposite first coefficients
    at any two distinct roots of the affine product equation. -/
theorem roots_opposite {a₁ b₁ a₂ b₂ c e t g : ℝ}
    (hc : 0 < c) (he : 0 < e) (ht : t^2 = 1) (hg : t*g < 0)
    (different : a₁ ≠ a₂) (first : a₁*b₁ = -g) (second : a₂*b₂ = -g)
    (slope : e*(b₁-b₂) = t*c*(a₁-a₂)) : a₁*a₂ < 0 := by
  have vanishing : (a₁-a₂)*(e*b₁+t*c*a₂) = 0 := calc
    _ = e*(a₁*b₁-a₂*b₂) - a₂*(e*(b₁-b₂) - t*c*(a₁-a₂)) := by ring
    _ = 0 := by rw [first,second,slope]; ring
  have relation := (mul_eq_zero.mp vanishing).resolve_left (sub_ne_zero.mpr different)
  have identity : c*(a₁*a₂) = e*(t*g) := calc
    _ = t*a₁*(e*b₁+t*c*a₂) - t*e*(a₁*b₁) + (1-t^2)*c*a₁*a₂ := by ring
    _ = e*(t*g) := by rw [relation,first,ht]; ring
  exact neg_of_mul_neg_right (identity.trans_lt (mul_neg_of_pos_of_neg he hg)) hc.le

private theorem definite_form {a b c : ℝ}
    (nozero : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → a*x^2+b*x*y+c*y^2 ≠ 0)
    (x y : ℝ) (nonzero : x ≠ 0 ∨ y ≠ 0) :
    0 < a*(a*x^2+b*x*y+c*y^2) := by
  have disc : b^2-4*a*c < 0 := by
    by_contra! h
    have hd : 0 ≤ (b-0)^2 + 4*(-c)*a := by nlinarith only [h]
    obtain ⟨u,v,hn,he⟩ := (eigenline_iff_discriminant 0 (-c) a b).mpr hd
    apply nozero u v hn
    nlinarith only [he]
  have ha : a ≠ 0 := by simpa using nozero 1 0 (Or.inl one_ne_zero)
  by_cases hy : y = 0
  · have hx := nonzero.resolve_right (not_ne_iff.mpr hy)
    rw [hy]
    convert sq_pos_of_ne_zero (mul_ne_zero ha hx) using 1
    ring
  have ident :
      4*(a*(a*x^2+b*x*y+c*y^2)) = (2*a*x+b*y)^2-(b^2-4*a*c)*y^2 := by ring
  have hneg := mul_neg_of_neg_of_pos disc (sq_pos_of_ne_zero hy)
  linarith only [ident,hneg,sq_nonneg (2*a*x+b*y)]

/-- In the absence of a common left-right zero, the oriented areas of
    (F y,Q y) at any two nonzero inputs have the same strict sign. -/
theorem same_area_sign (F Q : BilinearTwo)
    (division : ∀ x y : Point, NonzeroPoint x → NonzeroPoint y →
      ¬ (evaluate F x y = 0 ∧ evaluate Q x y = 0))
    {y z : Point} (hy : NonzeroPoint y) (hz : NonzeroPoint z) :
    0 < area (mv F y) (mv Q y) * area (mv F z) (mv Q z) := by
  have hF : det F ≠ 0 := by
    simpa [det,combine] using
      division_implies_nonvanishing F Q division 1 0 (Or.inl one_ne_zero)
  let a := F.a*Q.c-F.c*Q.a
  let b := F.a*Q.d+F.b*Q.c-F.c*Q.b-F.d*Q.a
  let c := F.b*Q.d-F.d*Q.b
  have area_eq (u : Point) : area (mv F u) (mv Q u) =
      a*u.1^2+b*u.1*u.2+c*u.2^2 := by
    simp only [area,mv,a,b,c]; ring
  have form (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
      a*u^2+b*u*v+c*v^2 ≠ 0 := by
    intro hv
    let r : Point := (u,v)
    have nz : NonzeroPoint r := hn
    apply division (turn (mv F r)) r (turn_nonzero (mv_nonzero hF nz)) nz
    constructor
    · simp only [turn,mv,evaluate]; ring
    · calc
        _ = area (mv F r) (mv Q r) := by simp only [turn,mv,evaluate,area]; ring
        _ = 0 := (area_eq r).trans hv
  have yy := definite_form form y.1 y.2 hy
  have zz := definite_form form z.1 z.2 hz
  rw [← area_eq y] at yy
  rw [← area_eq z] at zz
  have prod := mul_pos yy zz
  rw [mul_mul_mul_comm] at prod
  exact pos_of_mul_pos_right prod (mul_self_nonneg a)

/-- Two opposite transfer coefficients have opposite scores. -/
theorem opposite_scores (F Q : BilinearTwo)
    (division : ∀ x y : Point, NonzeroPoint x → NonzeroPoint y →
      ¬ (evaluate F x y = 0 ∧ evaluate Q x y = 0))
    {x y u v : Point} {a b : ℝ} (hy : NonzeroPoint y) (hv : NonzeroPoint v)
    (first : mv F y = scale a (turn x)) (second : mv F v = scale b (turn u))
    (opposite : a*b < 0) : evaluate Q x y * evaluate Q u v < 0 := by
  have hp := same_area_sign F Q division hy hv
  rw [first,second] at hp
  have identity (w z : Point) (r : ℝ) :
      area (scale r (turn w)) (mv Q z) = -r*evaluate Q w z := by
    simp only [area,scale,turn,mv,evaluate]; ring
  rw [identity,identity,mul_mul_mul_comm,neg_mul_neg] at hp
  by_contra! not_neg
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg opposite.le not_neg)) hp

#print axioms transfer_product
#print axioms roots_opposite
#print axioms same_area_sign
#print axioms opposite_scores

end LOCC.Transfer
