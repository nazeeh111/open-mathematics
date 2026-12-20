import CliffordTrace
import SpinCrossing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
Construct both four-by-four Kraus operators at the zeros of the trace cubic.
The square root formulas include the singular endpoints.
-/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

def path (H : Gate) (t : ℝ) : Gate := 1+(t:ℂ) • H

private theorem square_coefficients {t a : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (ha : 0 ≤ a) :
    ∃ u v : ℝ, u*u+v*v = a ∧ u*v+v*u = a*t := by
  let x := Real.sqrt (a*(1+t))
  let y := Real.sqrt (a*(1-t))
  have xx : x^2 = a*(1+t) := Real.sq_sqrt (mul_nonneg ha (by linarith only [ht.1]))
  have yy : y^2 = a*(1-t) := Real.sq_sqrt (mul_nonneg ha (by linarith only [ht.2]))
  refine ⟨(x+y)/2,(x-y)/2,?_,?_⟩ <;> nlinarith only [xx,yy]

theorem path_kraus {H : Gate} (hh : axis H) {t a : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (ha : 0 ≤ a) :
    ∃ B : Gate, Bᴴ * B = (a:ℂ) • path H t := by
  obtain ⟨u,v,n,c⟩ := square_coefficients ht ha
  let B := (u:ℂ) • (1:Gate)+(v:ℂ) • H
  have hermitian : Bᴴ = B := by simp [B,conjTranspose_smul,hh.1]
  refine ⟨B,?_⟩
  rw [hermitian]
  calc
    _ = (((u:ℂ)*u+v*v) • (1:Gate)) + (((u:ℂ)*v+v*u) • H) := by
      simp only [B,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.one_mul,Matrix.mul_one,hh.2.1,smul_smul,add_smul,smul_add]
      abel
    _ = _ := by
      rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,
        ← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_add,n,c]
      rw [path,smul_add,smul_smul,Complex.ofReal_mul]

private def continuousEntries (A : ℝ → Gate) : Prop :=
  ∀ i j, Continuous (fun r => A r i j)

private theorem continuousEntries.mul {A B : ℝ → Gate}
    (ha : continuousEntries A) (hb : continuousEntries B) :
    continuousEntries (fun r => A r * B r) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun k _ => (ha i k).mul (hb k j))

private theorem continuousEntries.const (P : Gate) :
    continuousEntries (fun _ => P) := fun _ _ => continuous_const

theorem cycle_continuous (P Q R H : Gate) :
    Continuous (fun r => cycle P Q R (path H r)) := by
  have cont : continuousEntries (path H) := by
    intro i j
    simp only [path,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have main := ((((cont.mul (.const P)).mul cont).mul (.const Q)).mul cont).mul (.const R)
  apply Complex.continuous_re.comp
  simp only [trace,diag_apply]
  exact continuous_finset_sum _ fun i _ => main i i

theorem cycle_scale (P Q R F : Gate) (a : ℝ) :
    cycle P Q R ((a:ℂ) • F) = a^3*cycle P Q R F := by
  simp only [cycle, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem filter_pair (P Q R H : Gate) (hh : axis H)
    (signs : cycle P Q R 1 < 0 ∧ 0 ≤ cycle P Q R (1-H) ∧ 0 ≤ cycle P Q R (1+H)) :
    ∃ B : Binary → Gate, instrument B ∧
      ∀ b, (∃ a t : ℝ, (B b)ᴴ * B b = (a:ℂ) • path H t) ∧
        cycle P Q R ((B b)ᴴ * B b) = 0 := by
  let f (t : ℝ) := -cycle P Q R (path H t)
  have cont : Continuous f := (cycle_continuous P Q R H).neg
  have h₀ : 0 < f 0 := by simpa [f,path] using signs.1
  have h₁ : f (-1) ≤ 0 := by simpa [f,path,sub_eq_add_neg] using signs.2.1
  have h₂ : f 1 ≤ 0 := by simpa [f,path] using signs.2.2
  obtain ⟨s,t,hs,ht,ns,pt,zs,zt⟩ :=
    LOCC.SpinCrossing.twoSidedZeros f cont (by norm_num : (-1:ℝ) < 0) zero_lt_one h₀ h₁ h₂
  obtain ⟨a,b,ha,hb,sum,weights⟩ := LOCC.SpinCrossing.complementaryWeights ns pt
  have moment : a*s+b*t = 0 := by simpa using weights 0 1
  obtain ⟨K,hK⟩ := path_kraus hh (show s ∈ Set.Icc (-1 : ℝ) 1 from
    ⟨hs.1,hs.2.trans zero_le_one⟩) ha.le
  obtain ⟨L,hL⟩ := path_kraus hh (show t ∈ Set.Icc (-1 : ℝ) 1 from
    ⟨le_trans (by norm_num) ht.1,ht.2⟩) hb.le
  let B : Binary → Gate := fun i => if i = 0 then K else L
  have k : B 0 = K := if_pos rfl
  have l : B 1 = L := if_neg (by decide)
  refine ⟨B,?_,?_⟩
  · unfold instrument
    rw [Fin.sum_univ_two,k,l,hK,hL,path,path,smul_add,smul_add,smul_smul,smul_smul,
      add_add_add_comm,← add_smul,← add_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← Complex.ofReal_add,← Complex.ofReal_add,sum,moment]
    simp
  · intro i
    have two : ∀ j : Binary, j = 0 ∨ j = 1 := by decide
    rcases two i with rfl | rfl
    · rw [k,hK]
      refine ⟨⟨a,s,rfl⟩,?_⟩
      rw [cycle_scale,show cycle P Q R (path H s) = 0 from neg_eq_zero.mp zs,mul_zero]
    · rw [l,hL]
      refine ⟨⟨b,t,rfl⟩,?_⟩
      rw [cycle_scale,show cycle P Q R (path H t) = 0 from neg_eq_zero.mp zt,mul_zero]

end

#print axioms filter_pair

end LOCC.QuquartTree
