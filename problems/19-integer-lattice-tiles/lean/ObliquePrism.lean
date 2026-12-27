import Prism
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! Volume of an oblique prism over a flat set, computed by parallel
slices. The base need not be a polytope. -/

open MeasureTheory Set
open scoped ENNReal

namespace IntegerLatticeTiles

noncomputable section

namespace Slicing

variable {k : ℕ}

theorem oblique_slice (i : Fin (k+1)) {F : Set (Vec (k+1))}
    {d : ℝ} (flat : ∀ x ∈ F, x i = d)
    {v : Vec (k+1)} (hv : v i ≠ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    {p : Vec k | along i p (d+t*v i) ∈ prism F v} =
      (fun u => u + t • drop i v) '' (drop i '' F) := by
  ext p
  constructor
  · rintro ⟨x,hx,s,hs,h⟩
    have e := congrFun h i
    simp only [along_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul,flat x hx] at e
    have he : t = s := mul_right_cancel₀ hv (add_left_cancel e)
    subst s
    have hp := congrArg (drop i) h
    rw [drop_along] at hp
    exact ⟨drop i x,mem_image_of_mem _ hx,hp.symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x,hx,t,ht,recover i ?_ ?_⟩
    · simp only [along_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul,flat x hx]
    · rw [drop_along]
      rfl

theorem oblique_volume (i : Fin (k+1)) {F : Set (Vec (k+1))} (hf : IsCompact F)
    {d : ℝ} (flat : ∀ x ∈ F, x i = d)
    {v : Vec (k+1)} (hv : v i ≠ 0) :
    volume (prism F v) = ENNReal.ofReal |v i| * volume (drop i '' F) := by
  let I := uIcc d (d + v i)
  have eq : (fun s => d+s*v i) '' Icc (0:ℝ) 1 = I := by
    change ((fun r => d+r) ∘ (fun s => s*v i)) '' _ = _
    rw [Set.image_comp,← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1),
        Set.image_mul_const_uIcc,Set.image_const_add_uIcc,zero_mul,add_zero,one_mul]
  have e (s : ℝ) : volume {p : Vec k | along i p s ∈ prism F v} =
      I.indicator (fun _ => volume (drop i '' F)) s := by
    by_cases hs : s ∈ I
    · rw [indicator_of_mem hs]
      rw [← eq] at hs
      obtain ⟨t,ht,rfl⟩ := hs
      rw [oblique_slice i flat hv ht,image_add_right,measure_preimage_add_right]
    · rw [indicator_of_not_mem hs]
      have h : {p : Vec k | along i p s ∈ prism F v} = ∅ := by
        apply eq_empty_of_forall_not_mem
        rintro p ⟨x,hx,u,hu,he⟩
        have hd := congrFun he i
        simp only [along_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul,flat x hx] at hd
        apply hs
        rw [← eq]
        exact ⟨u,hu,hd.symm⟩
      rw [h,measure_empty]
  rw [measure_planes i (compact_prism hf _).measurableSet]
  simp_rw [e]
  have hI : volume I = ENNReal.ofReal |v i| := by
    unfold I
    rw [Real.volume_interval,
      show d+v i-d = v i by ring]
  rw [lintegral_indicator measurableSet_uIcc, setLIntegral_const, hI,mul_comm]

#print axioms oblique_volume

end Slicing

end

end IntegerLatticeTiles
