import CompassClosure
import FiniteWitness
import Mathlib
import OAI.Geometry.PlaneColoring.Seven

/-!
# Relating unit-circle constructions to the constructible complex field

This file makes no use of the lower bound. It proves that the complex
field used for spectral transfer lies in the union of the finite rounds,
then reduces a colouring obstruction there to an eventual graph theorem.
-/
noncomputable section
namespace PlaneSix.UnitCompass
open Complex

abbrev Domain : IntermediateField ℚ ℂ :=
  sInf {K : IntermediateField ℚ ℂ | ∀ z : ℂ, z^2 ∈ K → z ∈ K}

lemma Rad.div {x y : ℝ} (hx : Rad x) (hy : Rad y) : Rad (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma Rad.of_sq {x : ℝ} (hx : Rad (x^2)) : Rad x := by
  have h := hx.root
  rw [Real.sqrt_sq_eq_abs] at h
  rcases le_total 0 x with pos | neg
  · rwa [abs_of_nonneg pos] at h
  · rw [abs_of_nonpos neg] at h
    simpa using h.neg

lemma Point.squared {z : ℂ} (h : Point z) : Rad (normSq z) := by
  rw [normSq_apply]
  exact (h.1.mul h.1).add (h.2.mul h.2)

private def points : Subfield ℂ where
  carrier := {z | Point z}
  zero_mem' := Built.zero.point
  one_mem' := Built.one.point
  add_mem' := fun hx hy => Point.add hx hy
  neg_mem' := fun hx => (Point.built hx).neg.point
  mul_mem' := fun hx hy => Point.mul hx hy
  inv_mem' := by
    intro z hz
    change Point z at hz
    change Point (z⁻¹)
    constructor
    · rw [Complex.inv_re]
      exact hz.1.div hz.squared
    · rw [Complex.inv_im]
      simpa using (hz.2.neg.div hz.squared)

lemma Point.of_sq {z : ℂ} (hs : Point (z^2)) : Point z := by
  have d : Rad (normSq z) := by
    apply Rad.of_sq
    rw [← map_pow]
    exact hs.squared
  have two : Rad 2 := by rw [show (2:ℝ)=1+1 by norm_num]; exact .add .one .one
  constructor <;> apply Rad.of_sq
  · have he : z.re^2 = (normSq z + (z^2).re)/2 := by
      rw [normSq_apply,pow_two z,mul_re]
      ring
    rw [he]
    exact (d.add hs.1).div two
  · have he : z.im^2 = (normSq z - (z^2).re)/2 := by
      rw [normSq_apply,pow_two z,mul_re]
      ring
    rw [he]
    exact (d.sub hs.1).div two

theorem domain_point (z : ↥Domain) : Point z.val := by
  let K : IntermediateField ℚ ℂ :=
    points.toIntermediateField (fun q : ℚ => by
      have hq : algebraMap ℚ ℂ q = (q : ℂ) := by
        simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) q
      rw [hq]
      exact SubfieldClass.ratCast_mem points q)
  have inc : Domain ≤ K := by
    apply sInf_le
    exact fun _ h => Point.of_sq h
  exact inc z.property

def roundGraph (n : ℕ) : SimpleGraph ↥(stage n) :=
  SimpleGraph.fromRel (fun x y => ‖x.val-y.val‖=1)

lemma edge_iff (n : ℕ) (x y : ↥(stage n)) :
    (roundGraph n).Adj x y ↔ ‖x.val-y.val‖=1 := by
  simp only [roundGraph, SimpleGraph.fromRel_adj, norm_sub_rev y.val x.val, or_self]
  exact and_iff_right_of_imp fun h he => by simp [he] at h

theorem seven_on_round (n : ℕ) : (roundGraph n).Colorable 7 := by
  obtain ⟨c,_,good⟩ := OAI.Problem160.exists_measurable_proper_seven
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨SimpleGraph.Coloring.mk (fun x : ↥(stage n) => c (e x.val)) ?_⟩
  intro x y xy
  apply good
  rw [e.dist_map, dist_eq_norm]
  exact (edge_iff n x y).mp xy

/-- An obstruction on the complex square-root closure suffices. -/
theorem eventual_of_domain
    (bad : ∀ c : ↥Domain → Fin 6, ∃ x y : ↥Domain, ‖x.val-y.val‖=1 ∧ c x = c y) :
    ∃ n, ∀ m ≥ n, (roundGraph m).chromaticNumber = 7 := by
  classical
  obtain ⟨V,hV⟩ := PlaneSix.finite_witness
    (fun x y : ↥Domain => ‖x.val-y.val‖=1) (by decide : 0<6) bad
  have allP : ∀ p ∈ V.image Subtype.val, Point p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact domain_point q
  obtain ⟨n,hn⟩ := common_stage _ allP
  refine ⟨n, fun m nm => ?_⟩
  apply (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G:=roundGraph m) (n:=6)).mpr
  refine ⟨seven_on_round m, ?_⟩
  rintro ⟨c⟩
  let f : (↥V) → ↥(stage m) := fun x =>
    ⟨x.val.val,stage_mono nm (hn _ (Finset.mem_image_of_mem _ x.property))⟩
  obtain ⟨x,y,hxy,eq⟩ := hV (fun a => c (f a))
  exact c.valid ((edge_iff m (f x) (f y)).mpr hxy) eq

#print axioms domain_point
#print axioms eventual_of_domain
end PlaneSix.UnitCompass
