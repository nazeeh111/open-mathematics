import MomentBounds
import Continuity
import Averaging
import ScoreCut

section

/-!
One uniform Gaussian envelope for all boundary points of the tile.
The coordinate norm used for the estimates below is the squared
Euclidean norm, even though the domain is written as a product.
-/

open Set MeasureTheory Filter

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t s : ℝ}

def extent (K : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) :=
  0 ≤ R ∧ ∀ x ∈ coordinates K, distanceSq 0 x ≤ R

theorem bounded_extent (h : IsIntegerTile K) : ∃ R, extent K R := by
  obtain ⟨R,hR⟩ := (coordinates_compact h).exists_bound_of_continuousOn
    (distanceSq_continuous 0).continuousOn
  exact ⟨max 0 R,le_max_left _ _,fun x hx =>
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hR x hx))).trans
      (le_max_right _ _)⟩

theorem distance_symm (x y : Fin n → ℝ) : distanceSq x y = distanceSq y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem distance_triangle (x y z : Fin n → ℝ) :
    distanceSq x z ≤ 2*distanceSq x y + 2*distanceSq y z := by
  unfold distanceSq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (z i - 2*y i + x i)]

theorem distance_extent (hr : extent K R) {x : Fin n → ℝ} (hx : x ∈ coordinates K)
    (y : Fin n → ℝ) :
    distanceSq y x ≤ 2*R + 2*distanceSq 0 y := by
  have h := distance_triangle y 0 x
  rw [distance_symm y 0] at h
  linarith only [h,hr.2 x hx]

theorem moment_extent (h : IsIntegerTile K) (hr : extent K R) (t : ℝ) (y : Fin n → ℝ) :
    moment K t y y ≤ 2*R + 2*distanceSq 0 y := by
  have hc := coordinates_compact h
  have cp : Continuous (posteriorDensity K t y) := (weight_continuous _ _).div_const _
  calc
    _ ≤ ∫ x in coordinates K, posteriorDensity K t y x * (2*R + 2*distanceSq 0 y) := by
      apply setIntegral_mono_on
        ((cp.mul (distanceSq_continuous y)).continuousOn.integrableOn_compact hc)
        ((cp.mul continuous_const).continuousOn.integrableOn_compact hc) hc.measurableSet
      intro x hx
      exact mul_le_mul_of_nonneg_left (distance_extent hr hx y) (posterior_pos h _ _ _).le
    _ = _ := by rw [integral_mul_const,posterior_unit h,one_mul]

def growth (R : ℝ) (y : Fin n → ℝ) := 1 + (2*R + 2*distanceSq 0 y)

theorem growth_ge_one (hr : 0 ≤ R) (y : Fin n → ℝ) : 1 ≤ growth R y :=
  le_add_of_nonneg_right (add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (distance_nonneg _ _)))

theorem growth_pos (hr : 0 ≤ R) (y : Fin n → ℝ) : 0 < growth R y :=
  zero_lt_one.trans_le (growth_ge_one hr y)

theorem growth_continuous (R : ℝ) : Continuous (growth (n := n) R) :=
  continuous_const.add (continuous_const.add (continuous_const.mul (distanceSq_continuous 0)))

def gaussianEnvelope (R t : ℝ) (y : Fin n → ℝ) :=
  (amplitude (t/2)^n * Real.exp (R/(4*t))) *
    ((2 + 2*R) * ((1+16*t) * weight (16*t) 0 y))

theorem envelope_integrable (R : ℝ) (ht : 0 < t) :
    Integrable (gaussianEnvelope (n := n) R t) := by
  have ha : 0 < 16*t := by positivity
  have hi : Integrable (kernel (n := n) (16*t)) := Integrable.of_integral_ne_zero
    ((kernel_unit n ha).trans_ne one_ne_zero)
  have he (y : Fin n → ℝ) :
      weight (16*t) 0 y = kernel (16*t) y / (amplitude (16*t))^n := by
    rw [kernel,mul_div_cancel_left₀ _ (pow_pos (amplitude_pos _) _).ne',weight,sub_zero]
  unfold gaussianEnvelope
  simp_rw [he]
  exact (((hi.div_const _).const_mul _).const_mul _).const_mul _

private theorem absorb_weight (ht : 0 < t) (y : Fin n → ℝ) :
    weight (4*t) 0 y * (1 + distanceSq 0 y) ≤ (1+16*t)*weight (16*t) 0 y := by
  let d := distanceSq 0 y
  let z := d/(16*t)
  have hz : 0 ≤ z := div_nonneg (distance_nonneg _ _) (by positivity)
  have h1 : Real.exp (-z) * (1+d) ≤ 1+16*t := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have le := Real.add_one_le_exp z
    have a := mul_le_mul_of_nonneg_right le (show 0 ≤ 16*t by positivity)
    have b : z*(16*t) = d := div_mul_cancel₀ _ (by positivity)
    linarith only [ht,hz,le,a,b]
  rw [weight_eq,weight_eq,show -distanceSq 0 y / (2 * (4*t)) = -z + -z by unfold z d; ring,
    show -distanceSq 0 y / (2 * (16*t)) = -z/2 by unfold z d; ring, Real.exp_add]
  calc
    _ = (Real.exp (-z) * (1+d)) * Real.exp (-z) := by unfold d; ring
    _ ≤ _ := mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith only [hz]))
      (Real.exp_pos _).le (by positivity)

theorem kernel_growth (hr : extent K R) {x : Fin n → ℝ} (hx : x ∈ coordinates K)
    (ht : 0 < t) (hs : t/2 ≤ s) (hu : s ≤ 2*t) (y : Fin n → ℝ) :
    kernel s (y-x) * growth R y ≤ gaussianEnvelope R t y := by
  have hp := lt_of_lt_of_le (half_pos ht) hs
  have hr0 := hr.1
  have ac : amplitude s ≤ amplitude (t/2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))))
      (by positivity))
  have he : -distanceSq x y/(2*s) ≤ R/(4*t) + -distanceSq 0 y/(2*(4*t)) := by
    have hd := div_le_div_of_nonneg_left (distance_nonneg x y) (by positivity : 0 < 2*s)
      (show 2*s ≤ 4*t by linarith)
    rw [neg_div]
    apply le_trans (neg_le_neg hd)
    have l : distanceSq 0 y ≤ 2*R + 2*distanceSq x y :=
      (distance_triangle 0 x y).trans (by linarith only [hr.2 x hx])
    rw [show -(distanceSq x y/(4*t)) = (-2*distanceSq x y)/(8*t) by ring,
      show R/(4*t)+ -distanceSq 0 y/(2*(4*t)) = (2*R-distanceSq 0 y)/(8*t) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [l]) (by positivity)
  have hw : weight s x y ≤ Real.exp (R/(4*t)) * weight (4*t) 0 y := by
    rw [weight_eq,weight_eq,← Real.exp_add]
    exact Real.exp_le_exp.mpr he
  have hg : growth R y ≤ (2+2*R) * (1+distanceSq 0 y) := by
    unfold growth
    nlinarith only [mul_nonneg hr0 (distance_nonneg (0:Fin n → ℝ) y)]
  change amplitude s ^ n * weight s x y * growth R y ≤ _
  calc
    _ ≤ (amplitude (t/2)^n * (Real.exp (R/(4*t)) * weight (4*t) 0 y)) *
        ((2+2*R) * (1+distanceSq 0 y)) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (amplitude_pos _).le ac _) hw
        (weight_pos _ _ _).le (pow_pos (amplitude_pos _) _).le) hg (growth_pos hr0 y).le
          (mul_nonneg (pow_pos (amplitude_pos _) _).le
            (mul_nonneg (Real.exp_pos _).le (weight_pos _ _ _).le))
    _ = (amplitude (t/2)^n * Real.exp (R/(4*t))) *
        ((2+2*R) * (weight (4*t) 0 y * (1+distanceSq 0 y))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (absorb_weight ht y) (by positivity))
        (mul_nonneg (pow_pos (amplitude_pos _) _).le (Real.exp_pos _).le)

theorem heat_growth (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) (hs : t/2 ≤ s) (hu : s ≤ 2*t) (y : Fin n → ℝ) :
    heatDensity K s y * growth R y ≤ gaussianEnvelope R t y := by
  rw [heat_eq,← integral_mul_const]
  have hc := coordinates_compact h
  have c : Continuous (fun x => kernel s (y-x) * growth R y) :=
    ((kernel_continuous s).comp (continuous_const.sub continuous_id)).mul continuous_const
  calc
    _ ≤ ∫ _ : Fin n → ℝ in coordinates K, gaussianEnvelope R t y :=
      setIntegral_mono_on (c.continuousOn.integrableOn_compact hc)
        (continuous_const.continuousOn.integrableOn_compact hc) hc.measurableSet
        (fun _ hx => kernel_growth hr hx ht hs hu y)
    _ = _ := tile_average h _

/-- A continuous density dominated after multiplication by the
common growth bound. -/
def Controlled (R : ℝ) (w : (Fin n → ℝ) → ℝ) :=
  Continuous w ∧ (∀ y, 0 ≤ w y) ∧ Integrable (fun y => w y * growth R y)

theorem kernel_controlled (hr : extent K R) {x : Fin n → ℝ} (hx : x ∈ coordinates K)
    (ht : 0 < t) : Controlled R (fun y => kernel t (y-x)) := by
  have c : Continuous (fun y => kernel t (y-x)) :=
    (kernel_continuous _).comp (continuous_id.sub continuous_const)
  refine ⟨c,fun y => (kernel_pos _ _).le,?_⟩
  apply (envelope_integrable R ht).mono' (c.mul (growth_continuous R)).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (kernel_pos _ _) (growth_pos hr.1 _))]
  exact kernel_growth hr hx ht (by linarith) (by linarith) y

theorem heat_controlled (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) : Controlled R (heatDensity K t) := by
  refine ⟨continuous_heat h t,fun y => (heatDensity_pos h _ _).le,?_⟩
  apply (envelope_integrable R ht).mono'
    ((continuous_heat h t).mul (growth_continuous R)).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (heatDensity_pos h _ _) (growth_pos hr.1 _))]
  exact heat_growth h hr ht (by linarith) (by linarith) y

theorem Controlled.product {w f : (Fin n → ℝ) → ℝ} (hw : Controlled R w)
    (cf : Continuous f) {C : ℝ} (hf : ∀ y, |f y| ≤ C * growth R y) :
    Integrable (fun y => w y * f y) := by
  apply (hw.2.2.const_mul C).mono' ((hw.1.mul cf).aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.2.1 y),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hf y) (hw.2.1 y)

#print axioms kernel_controlled
#print axioms heat_controlled

end

end IntegerLatticeTiles

end

section

/-!
Both densities used for the spatial averages solve the heat equation.
Record the diagonal derivatives of their negative log gradients together
with uniform bounds. A point source and a uniform tile source have the
same bounds on each fixed compact interval of positive variances.
-/

open MeasureTheory Filter Set

namespace IntegerLatticeTiles

noncomputable section

abbrev Vect (n : ℕ) := Fin n → ℝ

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t s : ℝ}

structure Flow (n : ℕ) where
  p : ℝ → Vect n → ℝ
  v : ℝ → Fin n → Vect n → ℝ
  d : ℝ → Fin n → Vect n → ℝ

def Flux (F : Flow n) (t : ℝ) (y : Vect n) :=
  (∑ i, F.d t i y - ∑ i, (F.v t i y)^2)/2

structure Caloric (F : Flow n) (R : ℝ) : Prop where
  pos : ∀ t, 0 < t → ∀ y, 0 < F.p t y
  unit : ∀ t, 0 < t → (∫ y, F.p t y) = 1
  cont : ∀ t, 0 < t → Continuous (F.p t)
  contV : ∀ t, 0 < t → ∀ i, Continuous (F.v t i)
  contD : ∀ t, 0 < t → ∀ i, Continuous (F.d t i)
  space : ∀ t, 0 < t → ∀ i y u, HasDerivAt (fun s => F.p t (slide y i s))
    (-(F.p t (slide y i u)) * F.v t i (slide y i u)) u
  spaceV : ∀ t, 0 < t → ∀ i y u, HasDerivAt (fun s => F.v t i (slide y i s))
    (F.d t i (slide y i u)) u
  time : ∀ t, 0 < t → ∀ y, HasDerivAt (fun s => F.p s y) (-(F.p t y) * Flux F t y) t
  boundV : ∀ t, 0 < t → ∀ i y, (F.v t i y)^2 ≤ growth R y / t^2
  boundD : ∀ t, 0 < t → ∀ i y, |F.d t i y| ≤ 1/t + growth R y / t^2
  dom : ∀ t, 0 < t → ∀ s, t/2 ≤ s → s ≤ 2*t → ∀ y,
    F.p s y * growth R y ≤ gaussianEnvelope R t y

def tileFlow (K : Set (EuclideanSpace ℝ (Fin n))) : Flow n where
  p := heatDensity K
  v := score K
  d := diagonal K

theorem tile_flux (h : IsIntegerTile K) (t : ℝ) (y : Vect n) :
    Flux (tileFlow K) t y =
      (laplace (information K t) y - gradientSquare (information K t) y)/2 := by
  have d : laplace (information K t) y = ∑ i, diagonal K t i y := by
    simp only [laplace,second_derivative h,diagonal]
  have v : gradientSquare (information K t) y = ∑ i, (score K t i y)^2 := by
    simp only [gradientSquare,(information_deriv h t y _ 0).deriv,slide_zero,score]
  rw [d,v]
  rfl

theorem heat_exp (h : IsIntegerTile K) (t : ℝ) (y : Vect n) :
    Real.exp (-information K t y) = heatDensity K t y := by
  rw [information,neg_neg,Real.exp_log (heatDensity_pos h _ _)]

theorem tile_caloric (h : IsIntegerTile K) (hr : extent K R) : Caloric (tileFlow K) R where
  pos t _ := heatDensity_pos h t
  unit _ ht := heat_unit h ht
  cont t _ := continuous_heat h t
  contV t _ := score_continuous h t
  contD t _ := diagonal_continuous h t
  space t _ i y u := by
    have hp := (information_deriv h t y i u).neg.exp
    simp only [heat_exp h,mul_neg,← neg_mul] at hp
    exact hp
  spaceV t _ i y u := score_partial h t y i u
  time t ht y := by
    have hp := (information_heat_equation h ht y).neg.exp
    simp only [heat_exp h,mul_neg,← neg_mul] at hp
    rw [tile_flux h]
    exact hp
  boundV t _ i y := by
    change ((y i - posteriorMean K t y i)/t)^2 ≤ _
    rw [div_pow]
    exact div_le_div_of_nonneg_right ((sq_deviation_le h t y i).trans
      ((moment_extent h hr t y).trans (le_add_of_nonneg_left zero_le_one))) (sq_nonneg _)
  boundD t ht i y := by
    change |1/t - coordinateVariance K t y i/t^2| ≤ _
    apply le_trans (abs_sub _ _)
    rw [abs_of_pos (by positivity : 0 < 1/t),
      abs_of_nonneg (div_nonneg (variance_nonneg h _ _ _) (sq_nonneg _))]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right ((variance_le_moment h t y i).trans
      ((moment_extent h hr t y).trans (le_add_of_nonneg_left zero_le_one))) (sq_nonneg _))
  dom _ ht _ hs hu := heat_growth h hr ht hs hu

def pointFlow (x : Vect n) : Flow n where
  p := fun t y => kernel t (y-x)
  v := fun t i y => (y i-x i)/t
  d := fun t _ _ => 1/t

theorem point_flux (t : ℝ) (x y : Vect n) :
    Flux (pointFlow x) t y = n/(2*t) - distanceSq x y/(2*t^2) := by
  simp only [Flux,pointFlow,div_pow,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,distanceSq]
  ring

theorem amplitude_time (ht : 0 < t) :
    HasDerivAt (fun u => amplitude u ^ n)
      (amplitude t ^ n * (-(n:ℝ)/(2*t))) t := by
  have e (s : ℝ) : amplitude s ^ n =
      Real.exp ((n:ℝ) * (-(Real.log (2 * Real.pi * s))/2)) := (Real.exp_nat_mul _ _).symm
  have d := ((((hasDerivAt_id' t).const_mul (2*Real.pi)).log
    (show 2*Real.pi*t ≠ 0 by positivity)).neg.div_const 2).const_mul (n:ℝ)
  simp_rw [e]
  convert d.exp using 1
  field_simp
  ring

theorem point_caloric (hr : extent K R) {x : Vect n} (hx : x ∈ coordinates K) :
    Caloric (pointFlow x) R where
  pos t _ _ := kernel_pos t _
  unit _ ht := kernel_translate ht x
  cont t _ := (kernel_continuous t).comp (continuous_id.sub continuous_const)
  contV t _ i := by
    change Continuous (fun y : Vect n => (y i-x i)/t)
    exact ((continuous_apply i).sub continuous_const).div_const _
  contD _ _ _ := continuous_const
  space t _ i y u := by
    have hv := (weight_slide_deriv y x i u t).const_mul (amplitude t ^ n)
    have e (s : ℝ) : (pointFlow x).p t (slide y i s) =
        amplitude t ^ n * weight t (slide y i s) x := kernel_symm t _ _
    simp only [e]
    convert hv using 1
    simp only [pointFlow]
    ring
  spaceV t _ i y u := by
    simp only [pointFlow,slide_coord]
    exact (((hasDerivAt_id' u).const_add (y i)).sub_const (x i)).div_const t
  time t ht y := by
    rw [point_flux]
    convert (amplitude_time (n := n) ht).mul (time_weight ht x y) using 1
    change -(amplitude t ^ n * weight t x y) * _ = _
    ring
  boundV t _ i y := by
    change ((y i - x i)/t)^2 ≤ _
    rw [div_pow]
    have hi : (y i-x i)^2 ≤ distanceSq x y :=
      Finset.single_le_sum (f := fun j => (y j-x j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [distance_symm] at hi
    exact div_le_div_of_nonneg_right (hi.trans ((distance_extent hr hx y).trans
      (le_add_of_nonneg_left zero_le_one))) (sq_nonneg _)
  boundD t ht _ y := by
    change |1/t| ≤ _
    rw [abs_of_pos (by positivity : 0 < 1/t)]
    exact le_add_of_nonneg_right (div_nonneg (growth_pos hr.1 _).le (sq_nonneg _))
  dom _ ht _ hs hu := kernel_growth hr hx ht hs hu

theorem Caloric.controlled {F : Flow n} (c : Caloric F R) (hr : 0 ≤ R) (ht : 0 < t) :
    Controlled R (F.p t) := by
  refine ⟨c.cont t ht,fun y => (c.pos t ht y).le,?_⟩
  apply (envelope_integrable R ht).mono'
    ((c.cont t ht).mul (growth_continuous _)).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (c.pos _ ht _) (growth_pos hr _))]
  exact c.dom t ht t (by linarith) (by linarith) _

#print axioms tile_caloric
#print axioms point_caloric

end

end IntegerLatticeTiles

end

section

/-!
A bounded test function of the scaled information and its first two
derivatives. All bounds are uniform in dimension and observation.
-/

open Set Real MeasureTheory Filter
namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t s : ℝ}

/-- Parameters for the truncated response. -/
structure Clip where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace Clip

variable (C : Clip)

def G := Cut.prim C.a C.b
def P := Cut.response C.a C.b
def Q := Cut.slope C.a C.b

def cap (C : Clip) := Real.sqrt (2*C.a) / C.a
def height (C : Clip) := -(C.G 0)
def level (C : Clip) := Real.sqrt (2*C.a)

theorem cap_pos : 0 < C.cap := by
  have := C.pos
  unfold cap
  positivity

theorem level_pos : 0 < C.level := by
  have := C.pos
  unfold level
  positivity

theorem height_nonneg : 0 ≤ C.height :=
  neg_nonneg.mpr (Cut.prim_bounds C.pos C.lt le_rfl).2

variable {r : ℝ}

theorem G_bound (hr : 0 ≤ r) : |C.G r| ≤ C.height := by
  obtain ⟨lo,hi⟩ := Cut.prim_bounds C.pos C.lt hr
  rw [G,abs_of_nonpos hi]
  exact neg_le_neg lo

theorem P_nonneg (hr : 0 ≤ r) : 0 ≤ C.P r :=
  (Cut.response_bounds C.pos C.lt hr).1

theorem P_bound (hr : 0 ≤ r) : |C.P r| ≤ C.cap := by
  rw [abs_of_nonneg (C.P_nonneg hr)]
  exact (Cut.response_bounds C.pos C.lt hr).2

theorem rP_bound (hr : 0 ≤ r) : |r*C.P r| ≤ C.level := by
  have hp := C.pos
  have hb := hp.trans C.lt
  rw [abs_of_nonneg (mul_nonneg hr (C.P_nonneg hr)),P,Cut.response,mul_left_comm]
  apply le_of_le_of_eq (mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg (2*C.a)))
    (show Real.sqrt (2*C.a) * 1 = C.level from mul_one _)
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
  linarith

theorem Q_nonpos (hr : 0 ≤ r) : C.Q r ≤ 0 :=
  (Cut.slope_bounds C.pos C.lt hr).1

theorem Q_bound (hr : 0 ≤ r) : |C.Q r| ≤ C.level / C.a^2 := by
  have hp := C.pos
  have hb := hp.trans C.lt
  rw [abs_of_nonpos (C.Q_nonpos hr),Q,Cut.slope,← mul_neg,level,
      ← mul_one_div (Real.sqrt (2*C.a)) (C.a^2)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h1 := one_div_le_one_div_of_le (pow_pos hp 2)
    (pow_le_pow_left₀ hp.le (show C.a ≤ C.a+r by linarith) 2)
  have h2 : 0 ≤ 1/(C.b+r)^2 := by positivity
  linarith only [h1,h2]

theorem rQ_bound (hr : 0 ≤ r) : r*(-C.Q r) ≤ C.cap :=
  (Cut.slope_bounds C.pos C.lt hr).2

theorem P_unit (hr : 0 ≤ r) : 2*r*(C.P r)^2 ≤ 1 :=
  Cut.unit_bound C.pos C.lt hr

theorem P_bulk {B : ℝ} (hl : C.a ≤ r) (hu : r ≤ B) :
    C.level*(1-2*B/C.b) ≤ 2*r*C.P r := Cut.bulk_bound C.pos C.lt hl hu

theorem G' (hr : 0 ≤ r) : HasDerivAt C.G (C.P r) r :=
  Cut.prim_deriv C.pos C.lt hr

theorem P' (hr : 0 ≤ r) : HasDerivAt C.P (C.Q r) r :=
  Cut.response_deriv C.pos C.lt hr

theorem G_comp {f : Vect n → ℝ} (c : Continuous f) (p : ∀ y, 0 ≤ f y) :
    Continuous (fun y => C.G (f y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact (C.G' (p y)).continuousAt.comp (c.continuousAt)

theorem P_comp {f : Vect n → ℝ} (c : Continuous f) (p : ∀ y, 0 ≤ f y) :
    Continuous (fun y => C.P (f y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact (C.P' (p y)).continuousAt.comp (c.continuousAt)

theorem Q_comp {f : Vect n → ℝ} (c : Continuous f) (p : ∀ y, 0 ≤ f y) :
    Continuous (fun y => C.Q (f y)) := by
  have ha := C.pos
  have hb := ha.trans C.lt
  have hc (a : ℝ) (hp : 0 < a) :
      Continuous (fun y => 1/(a+f y)^2) :=
    continuous_const.div ((continuous_const.add c).pow 2) (fun y =>
      pow_ne_zero 2 (add_pos_of_pos_of_nonneg hp (p y)).ne')
  exact continuous_const.mul ((hc _ ha).neg.add (hc _ hb))

end Clip

theorem scaled_continuous (h : IsIntegerTile K) (t : ℝ) :
    Continuous (scaledInfo K t) :=
  (continuous_info h t).div_const _

theorem scaled_spatial (h : IsIntegerTile K) (t : ℝ) (i : Fin n)
    (y : Vect n) (u : ℝ) :
    HasDerivAt (fun s => scaledInfo K t (slide y i s))
      (score K t i (slide y i u) / (n*t)) u :=
  (information_deriv h t y i u).div_const _

theorem scaled_time (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t) (y : Vect n) :
    HasDerivAt (fun s => scaledInfo K s y)
      ((Flux (tileFlow K) t y / n - scaledInfo K t y)/t) t := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  convert (information_heat_equation h ht y).div
    ((hasDerivAt_id' t).const_mul (n:ℝ)) (show (n:ℝ)*t ≠ 0 by positivity) using 1
  rw [tile_flux h,scaledInfo]
  field_simp
  ring

#print axioms scaled_time
#print axioms Clip.rP_bound

end

end IntegerLatticeTiles

end

section

/-!
Growth estimates used to justify integration by parts and the exchange
of a variance derivative with the integral. A product of two controlled
first derivatives has at most quadratic growth.
-/

open Set Real MeasureTheory Filter
namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t s : ℝ}
    {f g : Vect n → ℝ} {F : Flow n}

def Moderate (R : ℝ) (f : Vect n → ℝ) :=
  Continuous f ∧ ∃ A : ℝ, ∀ y, |f y| ≤ A * growth R y

theorem Moderate.add (hf : Moderate R f) (hg : Moderate R g) :
    Moderate R (fun y => f y + g y) := by
  obtain ⟨cf,a,ha⟩ := hf
  obtain ⟨cg,b,hb⟩ := hg
  refine ⟨cf.add cg,a+b,fun y => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha y) (hb y))

theorem Moderate.sub (hf : Moderate R f) (hg : Moderate R g) :
    Moderate R (fun y => f y - g y) := by
  obtain ⟨cf,a,ha⟩ := hf
  obtain ⟨cg,b,hb⟩ := hg
  refine ⟨cf.sub cg,a+b,fun y => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (ha y) (hb y))

theorem Moderate.const_mul (hf : Moderate R f) (b : ℝ) :
    Moderate R (fun y => b * f y) := by
  obtain ⟨cf,a,ha⟩ := hf
  refine ⟨continuous_const.mul cf,|b| * a,fun y => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha y) (abs_nonneg _)

theorem Moderate.mul (hg : Moderate R g) (cf : Continuous f)
    {a : ℝ} (hf : ∀ y, |f y| ≤ a) :
    Moderate R (fun y => f y * g y) := by
  obtain ⟨cg,b,hb⟩ := hg
  refine ⟨cf.mul cg,a*b,fun y => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (hf y) (hb y) (abs_nonneg _) ((abs_nonneg _).trans (hf y))

theorem Moderate.integrable (hf : Moderate R f) (hr : 0 ≤ R)
    (c : Caloric F R) (ht : 0 < t) :
    Integrable (fun y => F.p t y * f y) := by
  obtain ⟨cf,a,ha⟩ := hf
  exact (c.controlled hr ht).product cf ha

theorem Caloric.moderate_v (c : Caloric F R) (hr : 0 ≤ R) (ht : 0 < t) (i : Fin n) :
    Moderate R (F.v t i) := by
  refine ⟨c.contV t ht i,1+1/t^2,fun y => ?_⟩
  have e := c.boundV t ht i y
  have b := sq_nonneg (|F.v t i y| - 1)
  rw [add_mul,one_mul,one_div_mul_eq_div]
  nlinarith only [b,e,sq_abs (F.v t i y),abs_nonneg (F.v t i y),growth_ge_one hr y]

theorem Caloric.moderate_d (c : Caloric F R) (hr : 0 ≤ R) (ht : 0 < t) (i : Fin n) :
    Moderate R (F.d t i) := by
  refine ⟨c.contD t ht i,1/t+1/t^2,fun y => ?_⟩
  rw [add_mul,one_div_mul_eq_div,one_div_mul_eq_div]
  exact (c.boundD t ht i y).trans
    (add_le_add (div_le_div_of_nonneg_right (growth_ge_one hr y) ht.le) le_rfl)

theorem Caloric.moderate_pair {E : Flow n} (c : Caloric F R) (d : Caloric E R)
    (ht : 0 < t) (i : Fin n) :
    Moderate R (fun y => F.v t i y * E.v t i y) := by
  refine ⟨(c.contV t ht i).mul (d.contV _ ht i),1/t^2,fun y => ?_⟩
  rw [abs_mul,one_div_mul_eq_div]
  nlinarith only [sq_nonneg (|F.v t i y| - |E.v t i y|),sq_abs (F.v t i y),
    sq_abs (E.v t i y),c.boundV t ht i y,d.boundV t ht i y]

theorem Caloric.moderate_sq (c : Caloric F R) (ht : 0 < t) (i : Fin n) :
    Moderate R (fun y => (F.v t i y)^2) := by
  simp only [pow_two]
  exact c.moderate_pair c ht i

def fluxMax (n : ℕ) (t : ℝ) :=
  (n:ℝ) / 2 * (1/(t/2) + 2/(t/2)^2)

theorem fluxMax_nonneg (n : ℕ) (ht : 0 < t) : 0 ≤ fluxMax n t := by
  unfold fluxMax
  positivity

theorem Caloric.flux_bound (c : Caloric F R) (hr : 0 ≤ R)
    (ht : 0 < t) (hs : t/2 ≤ s) (y : Vect n) :
    |Flux F s y| ≤ fluxMax n t * growth R y := by
  have hp := lt_of_lt_of_le (half_pos ht) hs
  let B := 1/(t/2)+2/(t/2)^2
  have h1 : 1/s ≤ growth R y/(t/2) :=
    (div_le_div_of_nonneg_right (growth_ge_one hr y) hp.le).trans
      (div_le_div_of_nonneg_left (growth_pos hr y).le (half_pos ht) hs)
  have h2 : growth R y/s^2 ≤ growth R y/(t/2)^2 :=
    div_le_div_of_nonneg_left (growth_pos hr _).le (by positivity)
      (pow_le_pow_left₀ (half_pos ht).le hs _)
  have hi (i : Fin n) : |F.d s i y - (F.v s i y)^2| ≤ B * growth R y := by
    apply le_trans (abs_sub _ _)
    rw [abs_of_nonneg (sq_nonneg (F.v s i y))]
    apply le_trans (add_le_add (c.boundD s hp i y) (c.boundV s hp i y))
    exact (add_le_add (add_le_add h1 h2) h2).trans_eq (by unfold B; ring)
  rw [Flux,← Finset.sum_sub_distrib,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have he := (Finset.abs_sum_le_sum_abs
    (fun i => F.d s i y - (F.v s i y)^2) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hi i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact le_trans (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2))
    (le_of_eq (by unfold B fluxMax; ring))

theorem Caloric.flux_continuous (c : Caloric F R) (ht : 0 < t) :
    Continuous (Flux F t) :=
  ((continuous_finset_sum _ (fun i _ => c.contD _ ht i)).sub
    (continuous_finset_sum _ (fun i _ => (c.contV _ ht i).pow 2))).div_const _

#print axioms Caloric.flux_bound

end

end IntegerLatticeTiles

end

section

/-!
A variance derivative tested against a bounded function of the
information. The same calculation covers the average over the noisy
tile and an average with a fixed starting point.
-/

open Set MeasureTheory Filter
namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t s : ℝ} {F : Flow n}

namespace Clip

variable (C : Clip)

def mean (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) :=
  ∫ y, F.p t y * C.G (scaledInfo K t y)

theorem mean_bounds (c : Caloric F R) (h : IsIntegerTile K) (ht : 0 < t) :
    |C.mean F K t| ≤ C.height := by
  have hi : Integrable (F.p t) := Integrable.of_integral_ne_zero ((c.unit t ht).trans_ne one_ne_zero)
  have hc := C.G_comp (scaled_continuous h t) (scaled_nonneg h ht)
  have b (y : Vect n) :
      ‖F.p t y * C.G (scaledInfo K t y)‖ ≤ F.p t y * C.height := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (c.pos _ ht _)]
    exact mul_le_mul_of_nonneg_left (C.G_bound (scaled_nonneg h ht y)) (c.pos _ ht _).le
  rw [mean,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  refine le_trans (integral_mono
    ((hi.mul_const _).mono' (((c.cont _ ht).mul hc).aestronglyMeasurable)
      (Eventually.of_forall b)).norm (hi.mul_const _) b) ?_
  rw [integral_mul_const,c.unit _ ht,one_mul]

def rateKernel (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Vect n) :=
  -(Flux F t y * C.G (scaledInfo K t y)) + (1/t) *
    (C.P (scaledInfo K t y) * (Flux (tileFlow K) t y/n) -
      scaledInfo K t y * C.P (scaledInfo K t y))

theorem differentiate (c : Caloric F R) (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t)
    (y : Vect n) :
    HasDerivAt (fun u => F.p u y * C.G (scaledInfo K u y))
      (F.p t y * C.rateKernel F K t y) t := by
  have dg := (C.G' (scaled_nonneg h ht y)).comp t (scaled_time h hn ht y)
  convert (c.time t ht y).mul dg using 1
  unfold rateKernel
  simp only [Function.comp_apply]
  ring

theorem continuous_rate (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) : Continuous (C.rateKernel F K t) := by
  have ci := scaled_continuous h t
  have cg := C.G_comp ci (scaled_nonneg h ht)
  have cp := C.P_comp ci (scaled_nonneg h ht)
  exact ((c.flux_continuous ht).mul cg).neg.add (continuous_const.mul
    ((cp.mul (((tile_caloric h hr).flux_continuous ht).div_const _)).sub (ci.mul cp)))

def rateMax (n : ℕ) (t : ℝ) :=
  fluxMax n t * C.height + 1/(t/2) * (C.cap * (fluxMax n t / n) + C.level)

theorem rateMax_nonneg (n : ℕ) (ht : 0 < t) : 0 ≤ C.rateMax n t := by
  have h1 := C.cap_pos
  have h2 := C.level_pos
  have h3 := C.height_nonneg
  have h4 := fluxMax_nonneg n ht
  unfold rateMax
  positivity

theorem rate_bound (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) (hs : t/2 ≤ s) (y : Vect n) :
    |C.rateKernel F K s y| ≤ C.rateMax n t * growth R y := by
  have hp := lt_of_lt_of_le (half_pos ht) hs
  have hy := scaled_nonneg h hp y
  have h1 := c.flux_bound hr.1 ht hs y
  have h2 := (tile_caloric h hr).flux_bound hr.1 ht hs y
  unfold rateKernel
  apply le_trans (abs_add_le _ _)
  rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/s)]
  have b := mul_le_mul h1 (C.G_bound hy) (abs_nonneg _) ((abs_nonneg _).trans h1)
  have d := div_le_div_of_nonneg_right h2 (show 0 ≤ (n:ℝ) by positivity)
  have e := mul_le_mul (C.P_bound hy) d (by positivity) C.cap_pos.le
  have j' := (C.rP_bound hy).trans (le_mul_of_one_le_right C.level_pos.le (growth_ge_one hr.1 y))
  have mix : |C.P (scaledInfo K s y) * (Flux (tileFlow K) s y/n) -
      scaledInfo K s y * C.P (scaledInfo K s y)| ≤
      C.cap * (fluxMax n t * growth R y / n) + C.level * growth R y := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
    exact add_le_add e j'
  exact (add_le_add b (mul_le_mul (one_div_le_one_div_of_le (half_pos ht) hs)
    mix (abs_nonneg _) (by positivity))).trans_eq (by unfold rateMax; ring)

theorem rate_integral (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) : Integrable (fun y => F.p t y * C.rateKernel F K t y) :=
  (c.controlled hr.1 ht).product (C.continuous_rate c h hr ht)
    (C.rate_bound c h hr ht (half_lt_self ht).le)

theorem mean_derivative (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (hn : 0 < n) (ht : 0 < t) :
    HasDerivAt (C.mean F K) (∫ y, F.p t y * C.rateKernel F K t y) t := by
  have ineq (s : ℝ) (hs : s ∈ Metric.ball t (t/2)) : t/2 ≤ s ∧ s ≤ 2*t := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
    constructor <;> linarith
  have cn (s : ℝ) (hs : 0 < s) :
      Continuous (fun y => F.p s y * C.G (scaledInfo K s y)) :=
    (c.cont s hs).mul (C.G_comp (scaled_continuous h s) (scaled_nonneg h hs))
  have hi : Integrable (F.p t) :=
    Integrable.of_integral_ne_zero ((c.unit t ht).trans_ne one_ne_zero)
  have hb : ∀ y, ∀ s ∈ Metric.ball t (t/2),
      ‖F.p s y * C.rateKernel F K s y‖ ≤ C.rateMax n t * gaussianEnvelope R t y := by
    intro y s hs
    obtain ⟨a,b⟩ := ineq s hs
    have p := c.pos s (lt_of_lt_of_le (half_pos ht) a) y
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos p]
    apply le_trans (mul_le_mul_of_nonneg_left (C.rate_bound c h hr ht a y) p.le)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c.dom _ ht _ a b _) (C.rateMax_nonneg _ ht)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => F.p s y * C.G (scaledInfo K s y))
    (F' := fun s y => F.p s y * C.rateKernel F K s y)
    (bound := fun y => C.rateMax n t * gaussianEnvelope R t y)
    (half_pos ht) ?_ ?_ (C.rate_integral c h hr ht).aestronglyMeasurable
    (Eventually.of_forall hb) ((envelope_integrable R ht).const_mul _)
    (Eventually.of_forall fun y s hs => C.differentiate c h hn
      (lt_of_lt_of_le (half_pos ht) (ineq _ hs).1) y)).2
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (cn _ hs).aestronglyMeasurable
  · apply (hi.mul_const C.height).mono' (cn t ht).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (c.pos _ ht _)]
    exact mul_le_mul_of_nonneg_left (C.G_bound (scaled_nonneg h ht y)) (c.pos _ ht _).le

#print axioms mean_derivative
end Clip

end

end IntegerLatticeTiles

end

section

/-!
Use a single divergence identity for both kinds of averages.
The vector field has a term from the source density and one from
the tile's score.
-/

open Set MeasureTheory Filter

namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t : ℝ} {F : Flow n}

namespace Clip

variable (C : Clip)

def current (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (i : Fin n) (y : Vect n) :=
  t/2 * (C.G (scaledInfo K t y) * F.v t i y) -
    (1/(2*(n:ℝ))) * (C.P (scaledInfo K t y) * score K t i y)

def currentRate (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (i : Fin n) (y : Vect n) :=
  t/2 * (C.G (scaledInfo K t y) * (F.d t i y - (F.v t i y)^2)) -
    (1/(2*(n:ℝ))) * (C.P (scaledInfo K t y) * diagonal K t i y) +
    (1/(n:ℝ)) * (C.P (scaledInfo K t y) * (F.v t i y * score K t i y)) -
    (1/(2*(n:ℝ)^2*t)) * (C.Q (scaledInfo K t y) * (score K t i y)^2)

theorem current_moderate (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) (i : Fin n) : Moderate R (C.current F K t i) := by
  have ci := scaled_continuous h t
  have pos := scaled_nonneg h ht
  have u := (c.moderate_v hr.1 ht i).mul (C.G_comp ci pos) (fun y => C.G_bound (pos y))
  have v := ((tile_caloric h hr).moderate_v hr.1 ht i).mul
    (C.P_comp ci pos) (fun y => C.P_bound (pos y))
  exact (u.const_mul _).sub (v.const_mul _)

theorem currentRate_moderate (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) (i : Fin n) : Moderate R (C.currentRate F K t i) := by
  have ci := scaled_continuous h t
  have pos := scaled_nonneg h ht
  have d := tile_caloric h hr
  have u := ((c.moderate_d hr.1 ht i).sub (c.moderate_sq ht i)).mul
    (C.G_comp ci pos) (fun y => C.G_bound (pos y))
  have v := (d.moderate_d hr.1 ht i).mul (C.P_comp ci pos) (fun y => C.P_bound (pos y))
  have w := (c.moderate_pair d ht i).mul (C.P_comp ci pos) (fun y => C.P_bound (pos y))
  have z := (d.moderate_sq ht i).mul (C.Q_comp ci pos) (fun y => C.Q_bound (pos y))
  exact (((u.const_mul _).sub (v.const_mul _)).add (w.const_mul _)).sub (z.const_mul _)

set_option maxHeartbeats 1000000 in
theorem current_spatial (c : Caloric F R) (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t)
    (i : Fin n) (y : Vect n) (u : ℝ) :
    HasDerivAt (fun r => F.p t (slide y i r) * C.current F K t i (slide y i r))
      (F.p t (slide y i u) * C.currentRate F K t i (slide y i u)) u := by
  have hp := scaled_nonneg h ht (slide y i u)
  have da := (C.G' hp).comp u (scaled_spatial h t i y u)
  have db := (C.P' hp).comp u (scaled_spatial h t i y u)
  have ua := (da.mul (c.spaceV t ht i y u)).const_mul (t/2)
  have ub := (db.mul (score_partial h t y i u)).const_mul (1/(2*(n:ℝ)))
  convert (c.space t ht i y u).mul (ua.sub ub) using 1
  simp only [Function.comp_apply,currentRate]
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem current_integral (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (hn : 0 < n) (ht : 0 < t) (i : Fin n) :
    (∫ y, F.p t y * C.currentRate F K t i y) = 0 :=
  integral_partial_zero i
    ((C.current_moderate c h hr ht i).integrable hr.1 c ht)
    ((C.currentRate_moderate c h hr ht i).integrable hr.1 c ht)
    ((c.cont t ht).mul (C.currentRate_moderate c h hr ht i).1)
    (C.current_spatial c h hn ht i)

def totalCurrent (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Vect n) :=
  ∑ i, F.p t y * C.currentRate F K t i y

theorem total_integrable (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) : Integrable (C.totalCurrent F K t) :=
  integrable_finset_sum _ (fun i _ => (C.currentRate_moderate c h hr ht i).integrable hr.1 c ht)

theorem total_zero (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (hn : 0 < n) (ht : 0 < t) : (∫ y, C.totalCurrent F K t y) = 0 := by
  unfold totalCurrent
  rw [integral_finset_sum _ (fun i _ => (C.currentRate_moderate c h hr ht i).integrable hr.1 c ht)]
  exact Finset.sum_eq_zero (fun i _ => C.current_integral c h hr hn ht i)

def deviation (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Vect n) :=
  scaledInfo K t y + (∑ i, (score K t i y)^2)/(2*(n:ℝ)) -
    (∑ i, F.v t i y * score K t i y)/n

set_option maxHeartbeats 1200000 in
theorem balance (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (ht : 0 < t)
    (hn : 0 < n) (y : Vect n) :
    -t * (F.p t y * C.rateKernel F K t y) - C.totalCurrent F K t y =
      F.p t y * (C.P (scaledInfo K t y) * deviation F K t y +
        C.Q (scaledInfo K t y) * (∑ i, (score K t i y)^2) / (2*(n:ℝ)^2*t)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [rateKernel,totalCurrent,currentRate,Flux,tileFlow,deviation,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  field_simp
  ring

#print axioms total_zero
#print axioms balance
end Clip

end

end IntegerLatticeTiles

end

section

/-!
The current identity bounds the weighted discrepancy between information
and the linear Gaussian test. The estimate is uniform in the source
point, so no regularity of the boundary beyond finite area is needed
for this analytic step.
-/

open MeasureTheory Filter Set

namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t : ℝ} {F : Flow n}

theorem sum_score_sq (h : IsIntegerTile K) (t : ℝ) (y : Vect n) :
    ∑ i, (score K t i y)^2 = gradientSquare (information K t) y := by
  symm
  unfold gradientSquare
  apply Finset.sum_congr rfl
  intro i _
  rw [(information_deriv h t y i 0).deriv,slide_zero]
  rfl

namespace Clip

variable (C : Clip)

/-- Weight applied to the discrepancy from the supporting exponential. -/
def defect (F : Flow n) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Vect n) :=
  F.p t y * (C.P (scaledInfo K t y) * deviation F K t y)

theorem deviation_continuous (c : Caloric F R) (h : IsIntegerTile K) (ht : 0 < t) :
    Continuous (deviation F K t) :=
  ((scaled_continuous h t).add ((continuous_finset_sum _ (fun i _ =>
    (score_continuous h t i).pow 2)).div_const _)).sub
      ((continuous_finset_sum _ (fun i _ =>
        (c.contV t ht i).mul (score_continuous h t i))).div_const _)

theorem defect_continuous (c : Caloric F R) (h : IsIntegerTile K) (ht : 0 < t) :
    Continuous (C.defect F K t) :=
  (c.cont _ ht).mul ((C.P_comp (scaled_continuous h t) (scaled_nonneg h ht)).mul
    (deviation_continuous c h ht))

theorem residual_bounds (h : IsIntegerTile K) (ht : 0 < t) (hn : 0 < n) (y : Vect n) :
    0 ≤ (-C.Q (scaledInfo K t y)) * (∑ i, (score K t i y)^2) / (2*(n:ℝ)^2*t) ∧
    (-C.Q (scaledInfo K t y)) * (∑ i, (score K t i y)^2) / (2*(n:ℝ)^2*t) ≤ C.cap/(n*t) := by
  have hp := scaled_nonneg h ht y
  have hQ := neg_nonneg.mpr (C.Q_nonpos hp)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · exact div_nonneg (mul_nonneg hQ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  rw [sum_score_sq h]
  have he := (mul_le_mul_of_nonneg_left (gradient_scaled h ht hn y) hQ)
  have hm := mul_le_mul_of_nonneg_left (C.rQ_bound hp) (show 0 ≤ 2*(n:ℝ) by positivity)
  have hle : -C.Q (scaledInfo K t y) * gradientSquare (information K t) y ≤ 2*(n:ℝ)*C.cap := by
    linarith only [he,hm]
  apply le_trans (div_le_div_of_nonneg_right hle (by positivity : 0 ≤ 2*(n:ℝ)^2*t))
  exact le_of_eq (by field_simp; ring)

theorem defect_sandwich (c : Caloric F R) (h : IsIntegerTile K) (hn : 0 < n)
    (ht : 0 < t) (y : Vect n) :
    0 ≤ C.defect F K t y -
      (-t * (F.p t y * C.rateKernel F K t y) - C.totalCurrent F K t y) ∧
    C.defect F K t y -
      (-t * (F.p t y * C.rateKernel F K t y) - C.totalCurrent F K t y)
        ≤ F.p t y * (C.cap/(n*t)) := by
  have e : C.defect F K t y -
      (-t * (F.p t y * C.rateKernel F K t y) - C.totalCurrent F K t y) =
        F.p t y * ((-C.Q (scaledInfo K t y)) * (∑ i, (score K t i y)^2) /
          (2*(n:ℝ)^2*t)) := by
    rw [C.balance F K ht hn y,defect]
    ring
  rw [e]
  have b := C.residual_bounds h ht hn y
  have p := (c.pos _ ht y).le
  exact ⟨mul_nonneg p b.1,mul_le_mul_of_nonneg_left b.2 p⟩

theorem rate_and_current (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) : Integrable (fun y =>
        -t * (F.p t y * C.rateKernel F K t y) - C.totalCurrent F K t y) :=
  ((C.rate_integral c h hr ht).const_mul _).sub (C.total_integrable c h hr ht)

theorem defect_integrable (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (hn : 0 < n) (ht : 0 < t) : Integrable (C.defect F K t) := by
  let f := fun y => -t * (F.p t y * C.rateKernel F K t y) - C.totalCurrent F K t y
  have hi : Integrable f := C.rate_and_current c h hr ht
  have hc := C.defect_continuous c h ht
  have hp : Integrable (F.p t) :=
    Integrable.of_integral_ne_zero ((c.unit _ ht).trans_ne one_ne_zero)
  have hd : Integrable (fun y => C.defect F K t y - f y) := by
    apply (hp.mul_const (C.cap/(n*t))).mono'
      (hc.aestronglyMeasurable.sub hi.aestronglyMeasurable)
    refine Eventually.of_forall fun y => ?_
    simp only [Real.norm_eq_abs,Pi.sub_apply,f]
    rw [abs_of_nonneg (C.defect_sandwich c h hn ht y).1]
    exact (C.defect_sandwich c h hn ht y).2
  have e : C.defect F K t = fun y => C.defect F K t y - f y + f y :=
    funext (fun _ => (sub_add_cancel _ _).symm)
  rw [e]
  exact hd.add hi

theorem defect_bound (c : Caloric F R) (h : IsIntegerTile K) (hr : extent K R)
    (hn : 0 < n) (ht : 0 < t) :
    (∫ y, C.defect F K t y) ≤ -t * deriv (C.mean F K) t + C.cap/(n*t) := by
  have hp : Integrable (F.p t) :=
    Integrable.of_integral_ne_zero ((c.unit _ ht).trans_ne one_ne_zero)
  have hi := C.rate_and_current c h hr ht
  have hb : (∫ y, C.defect F K t y -
      (-t * (F.p t y * C.rateKernel F K t y) - C.totalCurrent F K t y))
      ≤ ∫ y, F.p t y * (C.cap/(n*t)) :=
    integral_mono ((C.defect_integrable c h hr hn ht).sub hi) (hp.mul_const _)
      (fun y => (C.defect_sandwich c h hn ht y).2)
  rw [integral_sub (C.defect_integrable c h hr hn ht) hi,
    integral_sub ((C.rate_integral c h hr ht).const_mul _) (C.total_integrable c h hr ht),
    integral_const_mul,C.total_zero c h hr hn ht,integral_mul_const,c.unit _ ht,
    ← (C.mean_derivative c h hr hn ht).deriv] at hb
  linarith only [hb]

#print axioms defect_bound
end Clip

end

end IntegerLatticeTiles

end

section

/-!
Linear Gaussian tilts and their two-point discrepancy. There are no
boundary integrals in these estimates. The formulas hold for arbitrary
observations, displacements and unit directions.
-/

open Real MeasureTheory
namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ}

def scoreVec (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Vect n) : Vect n :=
  fun i => score K t i y

def ip (u v : Vect n) : ℝ := ∑ i, u i * v i

theorem ip_comm (u v : Vect n) : ip u v = ip v u := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_square (u : Vect n) : ip u u = ∑ i, (u i)^2 := by
  simp only [ip,pow_two]

theorem ip_nonneg (u : Vect n) : 0 ≤ ip u u := by
  rw [ip_square]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem ip_smul (a : ℝ) (u v : Vect n) : ip (a • u) v = a * ip u v := by
  simp only [ip,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem ip_mul (a b : ℝ) (u v : Vect n) : ip (a • u) (b • v) = a*b * ip u v := by
  rw [ip_smul,ip_comm u (b • v),ip_smul,ip_comm v u,mul_assoc]

theorem ip_add (u v w : Vect n) : ip (u+v) w = ip u w + ip v w := by
  simp only [ip,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem ip_sub (u v w : Vect n) : ip (u-v) w = ip u w - ip v w := by
  simp only [ip,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem ip_add_square (u v : Vect n) :
    ip (u+v) (u+v) = ip u u + ip v v + 2*ip u v := by
  rw [ip_add,ip_comm u (u+v),ip_comm v (u+v),ip_add,ip_add,ip_comm v u]
  ring

theorem ip_sub_square (u v : Vect n) :
    ip (u-v) (u-v) = ip u u + ip v v - 2*ip u v := by
  rw [ip_sub,ip_comm u (u-v),ip_comm v (u-v),ip_sub,ip_sub,ip_comm v u]
  ring

theorem ip_abs (u v : Vect n) : 2*|ip u v| ≤ ip u u + ip v v := by
  have a := ip_nonneg (u-v)
  have b := ip_nonneg (u+v)
  rw [ip_sub_square] at a
  rw [ip_add_square] at b
  rcases le_total 0 (ip u v) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

theorem direction_bound {u v w : Vect n}
    (hu : ip u u ≤ 1) (hv : ip v v ≤ 1) (hw : ip w w = 1) :
    ip u w - ip v w ≤ Real.sqrt 2 + (-ip u v)/Real.sqrt 2 := by
  have he := ip_nonneg ((u-v) - Real.sqrt 2 • w)
  rw [ip_sub_square,ip_sub_square,ip_mul,hw,ip_comm (u-v) (Real.sqrt 2 • w),ip_smul,ip_comm w (u-v),
    ip_sub,Real.mul_self_sqrt (by norm_num)] at he
  have ht : 0 < Real.sqrt 2 := by positivity
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul,div_mul_cancel₀ _ ht.ne',Real.mul_self_sqrt (by norm_num)]
  linarith only [hu,hv,he]

def gaussianShift (t : ℝ) (z s : Vect n) := ip z s - t/2 * ip s s

theorem complete_square (ht : 0 < t) (z s : Vect n) :
    kernel t z * Real.exp (gaussianShift t z s) = kernel t (z-t • s) := by
  have e (x : Vect n) : kernel t x = amplitude t ^ n *
      Real.exp (-(ip x x)/(2*t)) := by rw [ip_square]; rfl
  rw [e,e,mul_assoc,← Real.exp_add,ip_sub_square,ip_mul,ip_comm z (t • s),ip_smul,
    ip_comm s z,gaussianShift]
  congr 2
  field_simp
  ring

theorem shift_add (t : ℝ) (z s v : Vect n) :
    gaussianShift t z (s+v) =
      gaussianShift t z s + gaussianShift t z v - t*ip s v := by
  simp only [gaussianShift]
  rw [ip_comm z (s+v),ip_add,ip_comm s z,ip_comm v z,ip_add_square]
  ring

def discrepancy (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (z y : Vect n) :=
  information K t y - gaussianShift t z (scoreVec K t y)

theorem point_deviation (hn : 0 < n) (ht : 0 < t) (x y : Vect n) :
    Clip.deviation (pointFlow x) K t y = discrepancy K t (y-x) y/(n*t) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : ∑ i, (pointFlow x).v t i y * score K t i y =
      ip (y-x) (scoreVec K t y)/t := by
    simp only [pointFlow,ip,scoreVec,Pi.sub_apply,div_mul_eq_mul_div,Finset.sum_div]
  rw [Clip.deviation,e,discrepancy,gaussianShift,ip_square,scaledInfo]
  simp only [scoreVec]
  field_simp
  ring

theorem single_shift (h : IsIntegerTile K) (ht : 0 < t) (z y : Vect n) :
    kernel t z * Real.exp (-discrepancy K t z y) =
      heatDensity K t y * kernel t (z-t • scoreVec K t y) := by
  rw [discrepancy,neg_sub,sub_eq_add_neg,Real.exp_add,heat_exp h,← complete_square ht]
  ring

theorem paired_shift (h : IsIntegerTile K) (ht : 0 < t) (z y w : Vect n) :
    kernel t z * Real.exp (-discrepancy K t z y - discrepancy K t z w -
      t * ip (scoreVec K t y) (scoreVec K t w)) =
    heatDensity K t y * heatDensity K t w *
      kernel t (z-t • (scoreVec K t y + scoreVec K t w)) := by
  have he : -discrepancy K t z y - discrepancy K t z w -
      t * ip (scoreVec K t y) (scoreVec K t w) =
      -information K t y + -information K t w +
      gaussianShift t z (scoreVec K t y + scoreVec K t w) := by
    rw [shift_add,discrepancy,discrepancy]
    ring
  rw [he,Real.exp_add,Real.exp_add,heat_exp h,heat_exp h,← complete_square ht]
  ring

namespace Clip

def vector (C : Clip) (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Vect n) :=
  (C.P (scaledInfo K t y)/Real.sqrt n) • scoreVec K t y

theorem vector_unit (C : Clip) (h : IsIntegerTile K) (hn : 0 < n)
    (ht : 0 < t) (y : Vect n) : ip (C.vector K t y) (C.vector K t y) ≤ 1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [vector,ip_mul,← pow_two,div_pow,Real.sq_sqrt np.le,ip_square]
  simp only [scoreVec,sum_score_sq h]
  refine le_trans (mul_le_mul_of_nonneg_left (gradient_scaled h ht hn y) (by positivity)) ?_
  apply le_trans _ (C.P_unit (scaled_nonneg h ht y))
  exact le_of_eq (by field_simp; ring)

theorem vector_continuous (C : Clip) (h : IsIntegerTile K) (ht : 0 < t) :
    Continuous (C.vector K t) :=
  ((C.P_comp (scaled_continuous h t) (scaled_nonneg h ht)).div_const _).smul
    (continuous_pi fun i => score_continuous h t i)

#print axioms vector_unit
#print axioms paired_shift

end Clip

end

end IntegerLatticeTiles

end
