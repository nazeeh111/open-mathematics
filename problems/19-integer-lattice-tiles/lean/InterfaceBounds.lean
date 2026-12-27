import FluxEstimates

section

/-!
Bounds for the exponential terms in the two-sided test. On completing
the square the Gaussian on each interface is translated by a vector
depending on the observation. The two-density weight is summed using
the tiling identity. All integrands below are nonnegative.
-/
open MeasureTheory Filter Set
namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))} {t : ℝ}

theorem heat_sum (h : IsIntegerTile K) (ht : 0 < t)
    (y : Vec (k+1)) (S : Finset (Shift k)) :
    ∑ z ∈ S, heatDensity K t (y - shiftVec z) ≤ 1 := by
  have hu := reflected_unit ht y
  have hi := Integrable.of_integral_ne_zero (hu.trans_ne one_ne_zero)
  have e : ∑' z : Shift k, heatDensity K t (y-shiftVec z) = 1 := by
    refine Eq.trans ?_ hu
    rw [(tile_fundamentalDomain h).integral_eq_tsum'' _ hi]
    apply tsum_congr
    intro z
    rw [heat_eq]
    apply setIntegral_congr_fun (coordinates_compact h).measurableSet
    intro x _
    change kernel t (y - shiftVec z - x) = kernel t (y - (shiftVec z + x))
    rw [sub_add_eq_sub_sub]
  have hs : Summable (fun z : Shift k => heatDensity K t (y-shiftVec z)) := by
    by_contra hv
    rw [tsum_eq_zero_of_not_summable hv] at e
    exact zero_ne_one e
  exact (hs.sum_le_tsum S (fun _ _ => (heatDensity_pos h _ _).le)).trans e.le

def shiftOne (K : Set (Eucl (k+1))) (t : ℝ) (y : Vec (k+1)) :=
  y - t • scoreVec K t y

def shiftBoth (K : Set (Eucl (k+1))) (t : ℝ) (z : Shift k) (y : Vec (k+1)) :=
  y - t • (scoreVec K t y + scoreVec K t (y-shiftVec z))

def singleTest (K : Set (Eucl (k+1))) (t : ℝ) : Test k := fun _ p =>
  heatDensity K t p.2 * kernel t (shiftOne K t p.2 - p.1)

def doubleTest (K : Set (Eucl (k+1))) (t : ℝ) : Test k := fun z p =>
  heatDensity K t p.2 * heatDensity K t (p.2-shiftVec z) *
    kernel t (shiftBoth K t z p.2 - p.1)

theorem continuous_singleTest (h : IsIntegerTile K) (t : ℝ) (z : Shift k) :
    Continuous (singleTest K t z) := by
  have c : Continuous (shiftOne K t) :=
    continuous_id.sub (continuous_const.smul (continuous_scoreVec h t))
  exact ((continuous_heat h t).comp continuous_snd).mul
    ((kernel_continuous _).comp ((c.comp continuous_snd).sub continuous_fst))

theorem continuous_doubleTest (h : IsIntegerTile K) (t : ℝ) (z : Shift k) :
    Continuous (doubleTest K t z) := by
  have cv := continuous_scoreVec h t
  have cc : Continuous (fun y => y-shiftVec z) := continuous_id.sub continuous_const
  have c : Continuous (shiftBoth K t z) :=
    continuous_id.sub (continuous_const.smul (cv.add (cv.comp cc)))
  exact (((continuous_heat h t).comp continuous_snd).mul
    ((continuous_heat h t).comp (cc.comp continuous_snd))).mul
    ((kernel_continuous _).comp ((c.comp continuous_snd).sub continuous_fst))

theorem singleTest_eq (h : IsIntegerTile K) (ht : 0 < t) (z : Shift k) (p : Pair k) :
    singleTest K t z p = density t z p *
      Real.exp (-discrepancy K t (p.2-p.1) p.2) := by
  rw [singleTest,shiftOne,density,single_shift h ht,sub_right_comm p.2]

theorem doubleTest_eq (h : IsIntegerTile K) (ht : 0 < t) (z : Shift k) (p : Pair k) :
    doubleTest K t z p = density t z p * Real.exp
      (-discrepancy K t (p.2-p.1) p.2 - discrepancy K t (p.2-p.1) (p.2-shiftVec z) -
        t*ip (scoreVec K t p.2) (scoreVec K t (p.2-shiftVec z))) := by
  rw [doubleTest,shiftBoth,density,paired_shift h ht,sub_right_comm p.2]

namespace Faces
variable (A : Faces K)

theorem single_bound (ht : 0 < t) : A.admissible (singleTest K t) ∧
    A.avg (singleTest K t) ≤ 2*((k:ℝ)+1)*amplitude t := by
  have h := A.tile
  have hg := (heat_integrable h ht).mul_const (2*((k:ℝ)+1)*amplitude t)
  have pos (z : Shift k) (p : Pair k) : 0 ≤ singleTest K t z p := by
    rw [singleTest_eq h ht]
    exact mul_nonneg (density_positive _ _ _).le (Real.exp_pos _).le
  have le (y : Vec (k+1)) :
      ∑ z ∈ A.indexes, ∫ x, singleTest K t z (x,y) ∂faceMeasure K z ≤
        heatDensity K t y * (2*((k:ℝ)+1)*amplitude t) := by
    simp only [singleTest,integral_const_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (A.boundary_bound ht (shiftOne K t y))
      (heatDensity_pos h _ _).le
  have hm := A.nonneg_avg (continuous_singleTest h t) pos hg le
  rwa [integral_mul_const,heat_unit h ht,one_mul] at hm

theorem double_bound (ht : 0 < t) : A.admissible (doubleTest K t) ∧
    A.avg (doubleTest K t) ≤ 2*((k:ℝ)+1)*amplitude t := by
  have h := A.tile
  let M := 2*((k:ℝ)+1)*amplitude t
  have hm : 0 ≤ M := mul_nonneg (by positivity) (amplitude_pos _).le
  have hg := (heat_integrable h ht).mul_const M
  have pos (z : Shift k) (p : Pair k) : 0 ≤ doubleTest K t z p := by
    rw [doubleTest_eq h ht]
    exact mul_nonneg (density_positive _ _ _).le (Real.exp_pos _).le
  have le (y : Vec (k+1)) :
      ∑ z ∈ A.indexes, ∫ x, doubleTest K t z (x,y) ∂faceMeasure K z ≤
        heatDensity K t y * M := by
    simp only [doubleTest,integral_const_mul,mul_assoc,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (heatDensity_pos h t y).le
    calc
      _ ≤ ∑ z ∈ A.indexes, heatDensity K t (y-shiftVec z)*M := by
        apply Finset.sum_le_sum
        intro z hz
        exact mul_le_mul_of_nonneg_left (A.individual_bound ht (shiftBoth K t z y) hz)
          (heatDensity_pos h _ _).le
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left hm (heat_sum h ht y _)
  have hv := A.nonneg_avg (continuous_doubleTest h t) pos hg le
  rwa [integral_mul_const,heat_unit h ht,one_mul] at hv

#print axioms single_bound
#print axioms double_bound
end Faces
end Slicing

end

end IntegerLatticeTiles

end

section

/-!
Integrability of the discrepancy under the measure on interfaces.
A single translated Gaussian envelope suffices on the entire
boundary, including tiles with several neighbours on a facet.
-/

open MeasureTheory Filter Set

namespace IntegerLatticeTiles
noncomputable section

namespace Clip

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t : ℝ} (C : Clip)

private theorem defect_scalar {N r P A D g L c : ℝ}
    (hn : 0 < N) (ht : 0 < t) (hr : 0 ≤ r) (hp : 0 ≤ P) (hs : 0 ≤ A)
    (hg : 1 ≤ g) (hl : 0 ≤ L) (hP : P ≤ c) (hL : P*r ≤ L)
    (ha : A ≤ 2*N*r) (hd : 2*|D| ≤ g/t^2+A) :
    |P*(r + A/(2*N) - D/N)| ≤ (3*L+c/(N*t^2))*g := by
  have a := mul_le_mul_of_nonneg_left ha hp
  have b := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*N by positivity)
  have hpa : P*A ≤ 2*N*L := by linarith only [a,b]
  have hg0 := zero_lt_one.trans_le hg
  have hc := mul_le_mul_of_nonneg_right hP (show 0 ≤ g/t^2 by positivity)
  have d := mul_le_mul_of_nonneg_left hd hp
  have hd' : P*|D| ≤ N*L + c*(g/t^2) := by
    linarith only [hc,d,hpa,mul_nonneg hp (show 0 ≤ g/t^2 by positivity)]
  have ha' : P*(A/(2*N)) ≤ L := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hpa]
  have hv : P*(|D|/N) ≤ L+c/(N*t^2)*g := by
    rw [← mul_div_assoc,div_le_iff₀ hn]
    exact hd'.trans (le_of_eq (by field_simp;ring))
  rw [abs_mul,abs_of_nonneg hp]
  have he := mul_le_mul_of_nonneg_left (abs_sub (r + A/(2*N)) (D/N)) hp
  rw [abs_of_nonneg (by positivity : 0 ≤ r+A/(2*N)),abs_div,abs_of_pos hn] at he
  linarith only [he,hL,ha',hv,le_mul_of_one_le_right hl hg]

theorem point_control (hr : extent K R) (_ht : 0 < t) {x : Vect n}
    (hx : x ∈ coordinates K) (y : Vect n) :
    ip (fun i => (pointFlow x).v t i y) (fun i => (pointFlow x).v t i y) ≤ growth R y/t^2 := by
  rw [ip_square]
  simp only [pointFlow,div_pow,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  change distanceSq x y ≤ growth R y
  rw [distance_symm]
  exact (distance_extent hr hx y).trans (le_add_of_nonneg_left zero_le_one)

theorem point_bound (h : IsIntegerTile K) (hr : extent K R) (hn : 0 < n)
    (ht : 0 < t) {x : Vect n} (hx : x ∈ coordinates K) (y : Vect n) :
    |C.defect (pointFlow x) K t y| ≤
      (3*C.level+C.cap/(n*t^2)) * gaussianEnvelope R t y := by
  let u := scoreVec K t y
  let v := fun i => (pointFlow x).v t i y
  have hu : ip u u ≤ 2*(n:ℝ)*scaledInfo K t y := by
    rw [ip_square]
    exact (sum_score_sq h t y).le.trans (gradient_scaled h ht hn y)
  have hv : 2*|ip v u| ≤ growth R y/t^2 + ip u u :=
    (ip_abs v u).trans (add_le_add (point_control hr ht hx y) le_rfl)
  have hp := scaled_nonneg h ht y
  have hb := defect_scalar (show (0:ℝ) < n by exact_mod_cast hn) ht hp
    (C.P_nonneg hp) (ip_nonneg u) (growth_ge_one hr.1 y)
    C.level_pos.le ((le_abs_self _).trans (C.P_bound hp))
    ((mul_comm _ _).le.trans ((le_abs_self _).trans (C.rP_bound hp))) hu hv
  rw [ip_square] at hb
  rw [defect,abs_mul]
  rw [abs_of_pos (show 0 < (pointFlow x).p t y from kernel_pos _ _)]
  apply le_trans (mul_le_mul_of_nonneg_left hb (kernel_pos _ _).le)
  rw [mul_left_comm]
  have hl := C.level_pos
  have hc := C.cap_pos
  exact mul_le_mul_of_nonneg_left (kernel_growth hr hx ht (by linarith) (by linarith) y)
    (by positivity)

theorem point_continuous (h : IsIntegerTile K) (ht : 0 < t) :
    Continuous (fun p : Vect n × Vect n => C.defect (pointFlow p.1) K t p.2) := by
  have c := (C.P_comp (scaled_continuous h t) (scaled_nonneg h ht)).comp
    (continuous_snd : Continuous (Prod.snd : Vect n × Vect n → Vect n))
  have s (i : Fin n) := (score_continuous h t i).comp
    (continuous_snd : Continuous (Prod.snd : Vect n × Vect n → Vect n))
  have d (i : Fin n) : Continuous (fun p : Vect n × Vect n => (p.2 i - p.1 i)/t) :=
    (((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply i).comp continuous_fst)).div_const _
  exact ((kernel_continuous t).comp (continuous_snd.sub continuous_fst)).mul
    (c.mul ((((scaled_continuous h t).comp continuous_snd).add
      ((continuous_finset_sum _ (fun i _ => (s i).pow 2)).div_const _)).sub
      ((continuous_finset_sum _ (fun i _ => (d i).mul (s i))).div_const _)))

open Slicing

def surfaceDefect {k : ℕ} (J : Set (Eucl (k+1))) (t : ℝ) : Test k :=
  fun _ p => C.defect (pointFlow p.1) J t p.2

theorem surface_ok {k : ℕ} {J : Set (Eucl (k+1))} (A : Faces J) (ht : 0 < t) :
    A.admissible (C.surfaceDefect J t) := by
  obtain ⟨R,hr⟩ := bounded_extent A.tile
  exact A.envelope_ok (fun _ => C.point_continuous A.tile ht)
    ((envelope_integrable R ht).const_mul (3*C.level+C.cap/((↑(k+1):ℝ)*t^2)))
    (fun _ _ _ hx y => C.point_bound A.tile hr (Nat.succ_pos k) ht hx y)

#print axioms surface_ok
end Clip

end

end IntegerLatticeTiles

end

section

/-!
The mixed Gaussian test absorbs a negative scalar product. Both
one-sided discrepancies are signed. The single-source exponential
terms pay exactly for replacing either coefficient by its uniform
upper bound.
-/

open Real MeasureTheory
namespace IntegerLatticeTiles
noncomputable section

private theorem replace_coefficient {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : p ≤ c) (hv : q ≤ c) (D : ℝ) :
    p*q*D ≤ c*(p*D) + c^2 * Real.exp (-D) := by
  have he : p*(c-q) ≤ c^2 := by
    rw [sq]
    exact mul_le_mul hu (sub_le_self _ hq) (sub_nonneg.mpr hv) (hp.trans hu)
  have hd : -D ≤ Real.exp (-D) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h := (mul_le_mul_of_nonneg_left hd (mul_nonneg hp (sub_nonneg.mpr hv))).trans
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  linarith only [h]

theorem pair_scalar {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : p ≤ c) (hv : q ≤ c) (D E a : ℝ) :
    p*q*(-a) ≤ c*(p*D + q*E) +
      c^2 * (Real.exp (-D) + Real.exp (-E) + Real.exp (-D-E-a)) := by
  have he : p*q ≤ c^2 := by rw [sq]; exact mul_le_mul hu hv hq (hp.trans hu)
  have ha : -D-E-a ≤ Real.exp (-D-E-a) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h := (mul_le_mul_of_nonneg_left ha (mul_nonneg hp hq)).trans
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  linarith only [h,replace_coefficient hp hq hu hv D,replace_coefficient hq hp hv hu E]

namespace Clip
variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ} (C : Clip)

theorem pair_unweighted (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t) (z y w : Vect n) :
    -ip (C.vector K t y) (C.vector K t w) ≤ C.cap *
      (C.P (scaledInfo K t y) * (discrepancy K t z y/(n*t)) +
       C.P (scaledInfo K t w) * (discrepancy K t z w/(n*t))) +
      C.cap^2/(n*t) *
        (Real.exp (-discrepancy K t z y) + Real.exp (-discrepancy K t z w) +
         Real.exp (-discrepancy K t z y-discrepancy K t z w -
           t*ip (scoreVec K t y) (scoreVec K t w))) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hy := scaled_nonneg h ht y
  have hw := scaled_nonneg h ht w
  have hp := pair_scalar (C.P_nonneg hy) (C.P_nonneg hw)
    ((le_abs_self _).trans (C.P_bound hy)) ((le_abs_self _).trans (C.P_bound hw))
    (discrepancy K t z y) (discrepancy K t z w) (t*ip (scoreVec K t y) (scoreVec K t w))
  rw [vector,vector,ip_mul,div_mul_div_comm,Real.mul_self_sqrt np.le]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hp
    (by positivity : (0:ℝ) ≤ n*t)).trans (le_of_eq ?_))
  · field_simp
    ring
  · ring

open Slicing
variable {k : ℕ} {J : Set (Eucl (k+1))}

theorem paired_discrepancy (h : IsIntegerTile J) (ht : 0 < t) (z : Shift k)
    (p : Pair k) :
    density t z p * (-ip (C.vector J t p.2) (C.vector J t (p.2-shiftVec z))) ≤
    C.cap * (C.surfaceDefect J t z p + switch (C.surfaceDefect J t) z p) +
    C.cap^2/((↑(k+1):ℝ)*t) * (singleTest J t z p + switch (singleTest J t) z p +
      doubleTest J t z p) := by
  let x := p.1
  let y := p.2
  let b := shiftVec z
  have e : changeSide z p.2 - changeSide z p.1 = p.2 - p.1 := by
    change p.2 + -b - (p.1 + -b) = _
    abel
  have hs := mul_le_mul_of_nonneg_left
    (C.pair_unweighted h (Nat.succ_pos k) ht (y-x) y (y-b)) (density_positive t z p).le
  simp only [surfaceDefect,switch,defect,point_deviation (Nat.succ_pos k) ht,
    singleTest_eq h ht,doubleTest_eq h ht,density,e]
  have ie (x y : Vect (k+1)) : (pointFlow x).p t y = kernel t (y-x) := rfl
  simp only [ie,e]
  exact hs.trans (le_of_eq (by
    simp only [x,y,b,density,show changeSide z p.2 = p.2-shiftVec z from rfl]
    ring))

theorem flux_pair (A : Faces J) (ht : 0 < t) {z : Shift k} (hz : z ∈ A.indexes)
    (p : Pair k) :
    Real.sqrt 2 * (A.boundaryTest t (C.vector J t) z p +
      switch (A.boundaryTest t (C.vector J t)) z p) ≤
    2*density t z p +
    (C.cap * (C.surfaceDefect J t z p + switch (C.surfaceDefect J t) z p) +
      C.cap^2/((↑(k+1):ℝ)*t) * (singleTest J t z p + switch (singleTest J t) z p +
        doubleTest J t z p)) := by
  have hu := C.vector_unit A.tile (Nat.succ_pos k) ht p.2
  have hv := C.vector_unit A.tile (Nat.succ_pos k) ht (p.2-shiftVec z)
  have h1 := direction_bound hu hv (A.norm_normal hz)
  have pos : 0 < Real.sqrt 2 := by positivity
  have hq := mul_le_mul_of_nonneg_right h1 pos.le
  rw [add_mul,Real.mul_self_sqrt (by norm_num),div_mul_cancel₀ _ pos.ne'] at hq
  have hs := mul_le_mul_of_nonneg_left hq (density_positive t z p).le
  have he : switch (A.boundaryTest t (C.vector J t)) z p =
      -(density t z p * ip (C.vector J t (p.2-shiftVec z)) (coord _ (A.N z))) := by
    have ed : changeSide z p.2 - changeSide z p.1 = p.2 - p.1 := by
      change p.2 + -shiftVec z - (p.1 + -shiftVec z) = _
      abel
    have neg (v w : Vect (k+1)) : ip v (-w) = -ip v w := by
      simp only [ip,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    simp only [switch,Slicing.Faces.boundaryTest,density,ed,A.flip _ (A.active hz),
      map_neg,neg,mul_neg]
    rfl
  rw [he,Slicing.Faces.boundaryTest]
  linarith only [hs,C.paired_discrepancy A.tile ht z p]

theorem average_pair (A : Faces J) (ht : 0 < t) :
    Real.sqrt 2 * A.avg (A.boundaryTest t (C.vector J t)) ≤
      normalizedArea J + C.cap * A.avg (C.surfaceDefect J t) +
      3*C.cap^2*amplitude t/t := by
  let V := A.boundaryTest t (C.vector J t)
  let M := C.cap^2/((↑(k+1):ℝ)*t)
  have v : A.admissible V := A.flux_ok zero_lt_one ht
    (C.vector_continuous A.tile ht) (C.vector_norm A.tile (Nat.succ_pos k) ht)
  have d := C.surface_ok A ht
  obtain ⟨l,hl⟩ := A.single_bound ht
  obtain ⟨b,hb⟩ := A.double_bound ht
  have rl := A.add_ok l (A.switch_ok l)
  have rd := A.add_ok d (A.switch_ok d)
  have re := A.add_ok rl b
  have rv := A.add_ok v (A.switch_ok v)
  have a1 := A.scale_ok (2:ℝ) (A.density_ok ht)
  have a2 := A.scale_ok C.cap rd
  have a3 := A.scale_ok M re
  have hle := A.avg_mono (A.scale_ok (Real.sqrt 2) rv)
    (A.add_ok a1 (A.add_ok a2 a3)) (fun z hz p => C.flux_pair A ht hz p)
  rw [A.avg_scale,A.avg_add v (A.switch_ok v),A.avg_switch,A.avg_add a1 (A.add_ok a2 a3),
    A.avg_scale,A.total_density ht,A.avg_add a2 a3,A.avg_scale,A.avg_scale,A.avg_add d (A.switch_ok d),
    A.avg_switch,A.avg_add rl b,A.avg_add l (A.switch_ok l),A.avg_switch] at hle
  have hp : 0 < (↑(k+1):ℝ) := by positivity
  have hm : 0 ≤ M := by unfold M; positivity
  have et : M * (2*((k:ℝ)+1)*amplitude t) =
      2*C.cap^2*amplitude t/t := by
    unfold M
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  unfold V at hle
  rw [div_eq_mul_inv] at et ⊢
  linarith only [hle,mul_le_mul_of_nonneg_left hl hm,mul_le_mul_of_nonneg_left hb hm,et]

#print axioms average_pair
end Clip

end

end IntegerLatticeTiles

end
