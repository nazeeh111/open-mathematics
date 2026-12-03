import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LOCC.NodeWinding

/-- Failure of a real eigenline is exactly negativity of the discriminant
    of the binary quadratic expressing linear dependence of v and Mv. -/
theorem eigenline_iff_discriminant (a b c d : ℝ) :
    (∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      x*(c*x+d*y) - y*(a*x+b*y) = 0) ↔
    0 ≤ (d-a)^2 + 4*b*c := by
  constructor
  · rintro ⟨x,y,nonzero,line⟩
    by_cases hx : x = 0
    · have hy := nonzero.resolve_left (not_ne_iff.mpr hx)
      have pairZero : b = 0 := by
        have product : b*(y*y) = 0 := by rw [hx] at line; nlinarith only [line]
        exact (mul_eq_zero.mp product).resolve_right (mul_ne_zero hy hy)
      simp [pairZero, sq_nonneg]
    · have identity :
          ((d-a)*x - 2*b*y)^2 =
            ((d-a)^2 + 4*b*c)*x^2 - 4*b*(x*(c*x+d*y)-y*(a*x+b*y)) := by ring
      rw [line, mul_zero, sub_zero] at identity
      refine nonneg_of_mul_nonneg_left ?_ (sq_pos_of_ne_zero hx)
      · rw [← identity]
        exact sq_nonneg _
  · intro discriminant
    by_cases hb : b = 0
    · exact ⟨0,1,Or.inr one_ne_zero,by simp [hb]⟩
    · let Δ := (d-a)^2 + 4*b*c
      let r := Real.sqrt Δ
      have r_sq : r^2 = Δ := Real.sq_sqrt discriminant
      refine ⟨2*b, d-a+r, Or.inl (mul_ne_zero (by norm_num) hb), ?_⟩
      have identity :
          2*b*(c*(2*b)+d*(d-a+r)) - (d-a+r)*(a*(2*b)+b*(d-a+r)) =
            b*(Δ-r^2) := by dsimp only [Δ]; ring
      rw [identity, r_sq, sub_self, mul_zero]

/-- A strictly negative discriminant makes the real two-by-two determinant
    pencil positive on every nonzero coordinate pair. -/
theorem negative_node_pencil_positive (a b c d x y : ℝ)
    (negative : (a+d)^2 - 4*(a*d-b*c) < 0)
    (nonzero : x ≠ 0 ∨ y ≠ 0) :
    0 < (x+y*a)*(x+y*d) - (y*b)*(y*c) := by
  have identity :
      4*((x+y*a)*(x+y*d) - (y*b)*(y*c)) =
        (2*x+(a+d)*y)^2 - ((a+d)^2 - 4*(a*d-b*c))*y^2 := by ring
  by_cases hy : y = 0
  · have hx := nonzero.resolve_right (not_ne_iff.mpr hy)
    simpa [hy] using mul_self_pos.mpr hx
  · have positive := mul_pos (neg_pos.mpr negative) (sq_pos_of_ne_zero hy)
    nlinarith only [identity, positive, sq_nonneg (2*x+(a+d)*y)]

abbrev Point := ℝ × ℝ

structure BilinearTwo where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def det (M : BilinearTwo) : ℝ := M.a*M.d-M.b*M.c

def evaluate (M : BilinearTwo) (x y : Point) : ℝ :=
  x.1*(M.a*y.1+M.b*y.2)+x.2*(M.c*y.1+M.d*y.2)

def area (u v : Point) : ℝ := u.1*v.2-u.2*v.1

def pull (M : BilinearTwo) (u v : Point) : BilinearTwo :=
  ⟨evaluate M u u, evaluate M u v, evaluate M v u, evaluate M v v⟩

def shift (N : BilinearTwo) (t : ℝ) (M : BilinearTwo) : BilinearTwo :=
  ⟨N.a-t*M.a, N.b-t*M.b, N.c-t*M.c, N.d-t*M.d⟩

theorem pull_determinant (M : BilinearTwo) (u v : Point) :
    det (pull M u v) = det M * (area u v)^2 := by
  simp only [det, pull, evaluate, area]
  ring

/-- Negative determinant gives two independent isotropic lines for the
    quadratic diagonal of any real bilinear form, including nonsymmetric forms. -/
theorem two_isotropic_lines (M : BilinearTwo) (negative : det M < 0) :
    ∃ u v : Point, area u v ≠ 0 ∧ evaluate M u u = 0 ∧ evaluate M v v = 0 := by
  let Δ := (M.b+M.c)^2 - 4*M.a*M.d
  have Δ_pos : 0 < Δ := by
    dsimp only [det] at negative
    dsimp only [Δ]
    nlinarith only [negative, sq_nonneg (M.b-M.c)]
  by_cases ha : M.a = 0
  · have off : M.b+M.c ≠ 0 := by
      intro h
      simp [Δ, ha, h] at Δ_pos
    refine ⟨(1,0),(-M.d,M.b+M.c), ?_, ?_, ?_⟩
    · simpa [area] using off
    · simp [evaluate, ha]
    · simp [evaluate, ha]
      ring
  · let r := Real.sqrt Δ
    have r_sq : r^2 = Δ := Real.sq_sqrt Δ_pos.le
    have r_ne : r ≠ 0 := (Real.sqrt_pos.2 Δ_pos).ne'
    refine ⟨(-(M.b+M.c)+r,2*M.a), (-(M.b+M.c)-r,2*M.a), ?_, ?_, ?_⟩
    · have h : area (-(M.b+M.c)+r,2*M.a) (-(M.b+M.c)-r,2*M.a) = 4*M.a*r := by
        unfold area
        dsimp only
        ring
      rw [h]
      exact mul_ne_zero (mul_ne_zero (by norm_num) ha) r_ne
    · have identity :
          evaluate M (-(M.b+M.c)+r,2*M.a) (-(M.b+M.c)+r,2*M.a) =
            M.a*(r^2-Δ) := by unfold evaluate; dsimp only [Δ]; ring
      rw [identity, r_sq, sub_self, mul_zero]
    · have identity :
          evaluate M (-(M.b+M.c)-r,2*M.a) (-(M.b+M.c)-r,2*M.a) =
            M.a*(r^2-Δ) := by unfold evaluate; dsimp only [Δ]; ring
      rw [identity, r_sq, sub_self, mul_zero]

theorem pull_shift (N M : BilinearTwo) (t : ℝ) (u v : Point) :
    pull (shift N t M) u v = shift (pull N u v) t (pull M u v) := by
  simp only [pull, shift, evaluate]
  congr 1 <;> ring

/-- A negative-determinant pencil provides both signed rays of the target
    line. This does not require a winding-number construction. -/
theorem opposite_signs_on_isotropic_lines (M N : BilinearTwo)
    (negative : det M < 0) (negative_pencil : ∀ t : ℝ, det (shift N t M) < 0) :
    ∃ u v : Point, area u v ≠ 0 ∧ evaluate M u u = 0 ∧ evaluate M v v = 0 ∧
      evaluate N u u * evaluate N v v < 0 := by
  obtain ⟨u,v,basis,zu,zv⟩ := two_isotropic_lines M negative
  let MB := pull M u v
  let NB := pull N u v
  have dMB : det MB < 0 := by
    change det (pull M u v) < 0
    rw [pull_determinant]
    exact mul_neg_of_neg_of_pos negative (sq_pos_of_ne_zero basis)
  have mb₀ : MB.a = 0 := zu
  have mb₁ : MB.d = 0 := zv
  have b_ne : MB.b ≠ 0 := by
    intro h
    simp [det, mb₀, mb₁, h] at dMB
  let t := NB.b / MB.b
  have pneg : det (shift NB t MB) < 0 := by
    change det (shift (pull N u v) t (pull M u v)) < 0
    rw [← pull_shift, pull_determinant]
    exact mul_neg_of_neg_of_pos (negative_pencil t) (sq_pos_of_ne_zero basis)
  have tb : NB.b - t*MB.b = 0 := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ b_ne, sub_self]
  simp only [det, shift, mb₀, mb₁, mul_zero, sub_zero, tb, zero_mul] at pneg
  exact ⟨u,v,basis,zu,zv,pneg⟩

def combine (M N : BilinearTwo) (u v : ℝ) : BilinearTwo :=
  ⟨u*M.a+v*N.a,u*M.b+v*N.b,u*M.c+v*N.c,u*M.d+v*N.d⟩

/-- A real determinant that is nonzero along a continuous path keeps its
    sign. Here the path stays within a nonvanishing two-dimensional pencil. -/
theorem sign_of_nonvanishing_pencil (M N : BilinearTwo) (negative : det M < 0)
    (nonvanishing : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → det (combine M N u v) ≠ 0) :
    ∀ t : ℝ, det (shift N t M) < 0 := by
  intro t
  let f (s : ℝ) := det (combine M N ((1-s)-s*t) s)
  have f₀ : f 0 = det M := by simp [f, det, combine]
  have f₁ : f 1 = det (shift N t M) := by simp [f, det, combine, shift, sub_eq_add_neg, add_comm]
  have first : Continuous (fun s : ℝ => (1-s)-s*t) :=
    (continuous_const.sub continuous_id).sub (continuous_id.mul continuous_const)
  have entry (m n : ℝ) : Continuous (fun s : ℝ => ((1-s)-s*t)*m+s*n) :=
    (first.mul continuous_const).add (continuous_id.mul continuous_const)
  have continuous : Continuous f :=
    ((entry M.a N.a).mul (entry M.d N.d)).sub ((entry M.b N.b).mul (entry M.c N.c))
  apply lt_of_not_ge
  intro terminal
  have bracket : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) :=
    ⟨by rw [f₀]; exact negative.le, by rwa [f₁]⟩
  obtain ⟨s, _, value⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    continuous.continuousOn bracket
  have parameters : (1-s)-s*t ≠ 0 ∨ s ≠ 0 := by
    by_cases zero : s = 0
    · exact Or.inl (by simp [zero])
    · exact Or.inr zero
  exact nonvanishing _ _ parameters value

theorem signed_rays_of_nonvanishing_pencil (M N : BilinearTwo) (negative : det M < 0)
    (nonvanishing : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → det (combine M N u v) ≠ 0) :
    ∃ u v : Point, area u v ≠ 0 ∧ evaluate M u u = 0 ∧ evaluate M v v = 0 ∧
      evaluate N u u * evaluate N v v < 0 :=
  opposite_signs_on_isotropic_lines M N negative (sign_of_nonvanishing_pencil M N negative nonvanishing)

def NonzeroPoint (x : Point) : Prop := x.1 ≠ 0 ∨ x.2 ≠ 0

private theorem right_kernel_of_zero_det (M : BilinearTwo) (zero : det M = 0) :
    ∃ y : Point, NonzeroPoint y ∧ M.a*y.1+M.b*y.2 = 0 ∧ M.c*y.1+M.d*y.2 = 0 := by
  by_cases first : M.a ≠ 0 ∨ M.b ≠ 0
  · refine ⟨(M.b,-M.a), ?_, ?_, ?_⟩
    · rcases first with ha | hb
      · exact Or.inr (neg_ne_zero.mpr ha)
      · exact Or.inl hb
    · dsimp; ring
    · dsimp
      unfold det at zero
      nlinarith only [zero]
  · push_neg at first
    obtain ⟨ha,hb⟩ := first
    by_cases second : M.c ≠ 0 ∨ M.d ≠ 0
    · refine ⟨(M.d,-M.c), ?_, ?_, ?_⟩
      · rcases second with hc | hd
        · exact Or.inr (neg_ne_zero.mpr hc)
        · exact Or.inl hd
      · simp [ha, hb]
      · dsimp; ring
    · push_neg at second
      exact ⟨(1,0),Or.inl one_ne_zero,by simp [ha],by simp [second.1]⟩

/-- A bilinear division map to the real plane gives an invertible scalar
    bilinear form for every nonzero real functional on the output. -/
theorem division_implies_nonvanishing (M N : BilinearTwo)
    (division : ∀ x y : Point, NonzeroPoint x → NonzeroPoint y →
      ¬ (evaluate M x y = 0 ∧ evaluate N x y = 0)) :
    ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → det (combine M N u v) ≠ 0 := by
  intro u v nonzero zero
  obtain ⟨y,hy,first,second⟩ := right_kernel_of_zero_det _ zero
  let Q : BilinearTwo :=
    ⟨M.a*y.1+M.b*y.2, M.c*y.1+M.d*y.2,
      N.a*y.1+N.b*y.2, N.c*y.1+N.d*y.2⟩
  have first_row : u*Q.a+v*Q.c = 0 := by
    dsimp [combine] at first
    dsimp only [Q]
    nlinarith only [first]
  have second_row : u*Q.b+v*Q.d = 0 := by
    dsimp [combine] at second
    dsimp only [Q]
    nlinarith only [second]
  have udet : u*det Q = 0 := calc
    _ = (u*Q.a+v*Q.c)*Q.d - (u*Q.b+v*Q.d)*Q.c := by unfold det; ring
    _ = 0 := by rw [first_row, second_row]; simp
  have vdet : v*det Q = 0 := calc
    _ = Q.a*(u*Q.b+v*Q.d) - Q.b*(u*Q.a+v*Q.c) := by unfold det; ring
    _ = 0 := by rw [first_row, second_row]; simp
  have det_Q : det Q = 0 := by
    rcases nonzero with hu | hv
    · exact (mul_eq_zero.mp udet).resolve_left hu
    · exact (mul_eq_zero.mp vdet).resolve_left hv
  obtain ⟨x,hx,mx,nx⟩ := right_kernel_of_zero_det Q det_Q
  apply division x y hx hy
  constructor
  · simpa only [evaluate, Q, mul_comm] using mx
  · simpa only [evaluate, Q, mul_comm] using nx

/-- Changing both input bases multiplies the scalar-form determinant by
    the two signed basis determinants. -/
def pullTwo (M : BilinearTwo) (u₀ u₁ v₀ v₁ : Point) : BilinearTwo :=
  ⟨evaluate M u₀ v₀, evaluate M u₀ v₁, evaluate M u₁ v₀, evaluate M u₁ v₁⟩

theorem pullTwo_determinant (M : BilinearTwo) (u₀ u₁ v₀ v₁ : Point) :
    det (pullTwo M u₀ u₁ v₀ v₁) = det M * area u₀ u₁ * area v₀ v₁ := by
  simp only [det, pullTwo, evaluate, area]
  ring

theorem pullTwo_combine (M N : BilinearTwo) (a b : ℝ) (u₀ u₁ v₀ v₁ : Point) :
    pullTwo (combine M N a b) u₀ u₁ v₀ v₁ =
      combine (pullTwo M u₀ u₁ v₀ v₁) (pullTwo N u₀ u₁ v₀ v₁) a b := by
  simp only [pullTwo, combine, evaluate]
  congr 1 <;> ring

def withBases (M : BilinearTwo) (L R : Point × Point) : BilinearTwo :=
  pullTwo M L.1 L.2 R.1 R.2

def basisProduct (L R : Point × Point) : ℝ := area L.1 L.2 * area R.1 R.2

/-- Given a real bilinear division map and two pairs of opposite combined
    basis orientation, one diagonal graph reaches both rays of the line
    where the first output coordinate vanishes. The nonzero witnesses are
    expressed as independent coordinate directions; their normalization
    does not change either sign. -/
theorem one_graph_has_both_signs (M N : BilinearTwo) (L R : Bool → Point × Point)
    (division : ∀ x y : Point, NonzeroPoint x → NonzeroPoint y →
      ¬ (evaluate M x y = 0 ∧ evaluate N x y = 0))
    (opposite : basisProduct (L false) (R false) * basisProduct (L true) (R true) < 0) :
    ∃ side : Bool, ∃ u v : Point,
      area u v ≠ 0 ∧ evaluate (withBases M (L side) (R side)) u u = 0 ∧
      evaluate (withBases M (L side) (R side)) v v = 0 ∧
      evaluate (withBases N (L side) (R side)) u u *
        evaluate (withBases N (L side) (R side)) v v < 0 := by
  have nonvanishing := division_implies_nonvanishing M N division
  have detM_ne : det M ≠ 0 := by
    simpa [det, combine] using nonvanishing 1 0 (Or.inl one_ne_zero)
  have basis_ne (side : Bool) : basisProduct (L side) (R side) ≠ 0 := by
    intro h
    cases side <;> simp [h] at opposite
  have shifted_ne (side : Bool) (a b : ℝ) (nonzero : a ≠ 0 ∨ b ≠ 0) :
      det (combine (withBases M (L side) (R side)) (withBases N (L side) (R side)) a b) ≠ 0 := by
    rw [withBases, withBases, ← pullTwo_combine, pullTwo_determinant, mul_assoc]
    exact mul_ne_zero (nonvanishing _ _ nonzero) (basis_ne side)
  have product :
      det (withBases M (L false) (R false)) * det (withBases M (L true) (R true)) < 0 := by
    rw [withBases, withBases, pullTwo_determinant, pullTwo_determinant]
    calc
      _ = (det M)^2 * (basisProduct (L false) (R false) * basisProduct (L true) (R true)) := by
        unfold basisProduct
        ring
      _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero detM_ne) opposite
  have choose : ∃ side : Bool, det (withBases M (L side) (R side)) < 0 := by
    by_cases negative : det (withBases M (L false) (R false)) < 0
    · exact ⟨false,negative⟩
    · refine ⟨true,lt_of_not_ge ?_⟩
      intro nonnegative
      exact (not_lt_of_ge (mul_nonneg (le_of_not_gt negative) nonnegative)) product
  obtain ⟨side,negative⟩ := choose
  exact ⟨side, signed_rays_of_nonvanishing_pencil _ _ negative (shifted_ne side)⟩

#print axioms eigenline_iff_discriminant
#print axioms negative_node_pencil_positive
#print axioms pull_determinant
#print axioms two_isotropic_lines
#print axioms opposite_signs_on_isotropic_lines
#print axioms sign_of_nonvanishing_pencil
#print axioms signed_rays_of_nonvanishing_pencil
#print axioms division_implies_nonvanishing
#print axioms pullTwo_determinant
#print axioms one_graph_has_both_signs

end LOCC.NodeWinding
