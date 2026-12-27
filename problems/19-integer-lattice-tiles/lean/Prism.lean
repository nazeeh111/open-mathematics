import TileDomain
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
Coordinate cuts and the volume of a prism. All coordinate calculations
use product Lebesgue measure. A prism over a graph has volume equal to
its base projection when extruded one unit in the missing direction.
-/

open MeasureTheory Set
open scoped ENNReal

namespace IntegerLatticeTiles

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ

namespace Slicing

variable {k : ℕ}

def axis (i : Fin (k+1)) : Vec (k+1) := Pi.single i 1

def drop (i : Fin (k+1)) (x : Vec (k+1)) : Vec k :=
  fun j => x (i.succAbove j)

def along (i : Fin (k+1)) (p : Vec k) (s : ℝ) : Vec (k+1) :=
  i.insertNth s p

@[simp] theorem along_at (i : Fin (k+1)) (p : Vec k) (s : ℝ) :
    along i p s i = s := Fin.insertNth_apply_same _ _ _

@[simp] theorem along_off (i : Fin (k+1)) (p : Vec k) (s : ℝ) (j : Fin k) :
    along i p s (i.succAbove j) = p j := Fin.insertNth_apply_succAbove _ _ _ _

@[simp] theorem drop_along (i : Fin (k+1)) (p : Vec k) (s : ℝ) :
    drop i (along i p s) = p := funext (along_off _ _ _)

@[simp] theorem rebuild (i : Fin (k+1)) (x : Vec (k+1)) :
    along i (drop i x) (x i) = x := by
  apply funext
  exact i.forall_iff_succAbove.mpr ⟨along_at _ _ _,fun j => along_off _ _ _ _⟩

theorem recover (i : Fin (k+1)) {x y : Vec (k+1)} (hi : x i = y i)
    (hd : drop i x = drop i y) : x = y := by
  calc
    x = along i (drop i x) (x i) := (rebuild _ _).symm
    _ = along i (drop i y) (y i) := by rw [hi,hd]
    _ = y := rebuild _ _

theorem drop_continuous (i : Fin (k+1)) : Continuous (drop i) :=
  continuous_pi (fun _ => continuous_apply _)

theorem along_continuous (i : Fin (k+1)) :
    Continuous (fun p : ℝ × Vec k => along i p.2 p.1) := by
  apply continuous_pi
  rw [i.forall_iff_succAbove]
  constructor
  · simp only [along_at]
    exact continuous_fst
  · intro j
    simp only [along_off]
    exact (continuous_apply j).comp continuous_snd

theorem along_add (i : Fin (k+1)) (x : Vec (k+1)) (u : ℝ) :
    along i (drop i x) (x i+u) = x + u • axis i := by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp [axis]
  · intro j
    simp [axis,drop,Fin.succAbove_ne]

theorem eq_add_axis (i : Fin (k+1)) {x y : Vec (k+1)} (hd : drop i x = drop i y) :
    y = x + (y i - x i) • axis i := by
  rw [← along_add,hd,show x i + (y i - x i) = y i by ring,rebuild]

@[simp] theorem drop_add_axis (i : Fin (k+1)) (x : Vec (k+1)) (s : ℝ) :
    drop i (x + s • axis i) = drop i x := by rw [← along_add,drop_along]

theorem measure_lines (i : Fin (k+1)) {S : Set (Vec (k+1))} (hs : MeasurableSet S) :
    volume S = ∫⁻ p : Vec k, volume {s : ℝ | along i p s ∈ S} := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  rw [← mp.measure_preimage hs.nullMeasurableSet]
  exact Measure.prod_apply_symm (mp.measurable hs)

theorem measure_planes (i : Fin (k+1)) {S : Set (Vec (k+1))} (hs : MeasurableSet S) :
    volume S = ∫⁻ s : ℝ, volume {p : Vec k | along i p s ∈ S} := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  rw [← mp.measure_preimage hs.nullMeasurableSet]
  exact Measure.prod_apply (mp.measurable hs)

def prism (F : Set (Vec (k+1))) (v : Vec (k+1)) :=
  {y | ∃ x ∈ F, ∃ s ∈ Icc (0:ℝ) 1, y = x + s • v}

theorem compact_prism {F : Set (Vec (k+1))} (hf : IsCompact F) (v : Vec (k+1)) :
    IsCompact (prism F v) := by
  have e : prism F v = (fun p : Vec (k+1) × ℝ => p.1 + p.2 • v) '' (F ×ˢ Icc (0:ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨x,hx,s,hs,h⟩
      exact ⟨⟨x,s⟩,⟨hx,hs⟩,h.symm⟩
    · rintro ⟨⟨x,s⟩,⟨hx,hs⟩,h⟩
      exact ⟨x,hx,s,hs,h.symm⟩
  rw [e]
  exact (hf.prod isCompact_Icc).image (by fun_prop)

theorem straight_section (i : Fin (k+1)) {F : Set (Vec (k+1))} (inj : InjOn (drop i) F)
    {x : Vec (k+1)} (hx : x ∈ F) :
    {s : ℝ | along i (drop i x) s ∈ prism F (axis i)} = Icc (x i) (x i+1) := by
  ext s
  constructor
  · rintro ⟨z,hz,u,hu,e⟩
    have hd := congrArg (drop i) e
    rw [drop_along,drop_add_axis] at hd
    have he := congrFun e i
    rw [← inj hx hz hd] at he
    simp only [along_at, Pi.add_apply, Pi.smul_apply,axis,Pi.single_eq_same,smul_eq_mul,
      mul_one] at he
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  · intro hs
    exact ⟨x,hx,s-x i,⟨by linarith [hs.1],by linarith [hs.2]⟩,by
      rw [← along_add,show x i+(s-x i)=s by ring]⟩

theorem straight_volume (i : Fin (k+1)) {F : Set (Vec (k+1))} (hf : IsCompact F)
    (inj : InjOn (drop i) F) :
    volume (prism F (axis i)) = volume (drop i '' F) := by
  rw [measure_lines i (compact_prism hf _).measurableSet]
  have e (p : Vec k) : volume {s : ℝ | along i p s ∈ prism F (axis i)} =
      (drop i '' F).indicator (fun _ => (1:ℝ≥0∞)) p := by
    by_cases hp : p ∈ drop i '' F
    · rw [indicator_of_mem hp]
      obtain ⟨x,hx,rfl⟩ := hp
      rw [straight_section i inj hx, Real.volume_Icc, show x i + 1 - x i = 1 by ring]
      simp
    · rw [indicator_of_not_mem hp]
      have h : {s : ℝ | along i p s ∈ prism F (axis i)} = ∅ := by
        apply eq_empty_of_forall_not_mem
        rintro s ⟨x,hx,u,_,he⟩
        have hd := congrArg (drop i) he
        rw [drop_along,drop_add_axis] at hd
        exact hp ⟨x,hx,hd.symm⟩
      rw [h,measure_empty]
  simp_rw [e]
  rw [lintegral_indicator (hf.image (drop_continuous i)).measurableSet]
  simp

#print axioms straight_volume

end Slicing

end

end IntegerLatticeTiles
