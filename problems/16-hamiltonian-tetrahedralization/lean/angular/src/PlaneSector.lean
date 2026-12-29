import PlaneDrawing
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.Combination

/-!
# Empty sectors from incidence in a planar drawing

A neighbor ray inside an oriented triangular sector gives an actual
point of intersection, different from the center, of the triangle and
the extra edge. The proof includes the case of a ray along either side.
-/

noncomputable section
open Set
open scoped Classical
namespace PlaneCharge

variable {x y z u v : Point}

theorem Sector.meet (positive : 0 < area x u v) (inside : Sector x u v z) (different : z ≠ x) :
    ∃ r ∈ segment ℝ x z, r ∈ convexHull ℝ ({x,u,v} : Set Point) ∧ r ≠ x := by
  let d := area x u v
  let a := area x z v
  let b := area x u z
  let t := d + (a+b)
  have hp : 0 < t := add_pos_of_pos_of_nonneg positive (add_nonneg inside.2 inside.1)
  have hd : 0 < d/t := div_pos positive hp
  have ha : 0 ≤ a/t := div_nonneg inside.2 hp.le
  have hb : 0 ≤ b/t := div_nonneg inside.1 hp.le
  have total : d/t + (a/t+b/t) = 1 := by
    rw [← add_div,← add_div,div_self hp.ne']
  let r := (a/t+b/t) • x + (d/t) • z
  refine ⟨r,⟨a/t+b/t,d/t,add_nonneg ha hb,hd.le,by rw [add_comm,total],rfl⟩,?_,?_⟩
  · have combo : (d/t) • x + ((a/t) • u + (b/t) • v) = r := by
      have aux : d • x + (a • u + b • v) = (a+b) • x + d • z := by
        apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
          Prod.smul_snd,smul_eq_mul,d,a,b,area] <;> ring
      unfold r
      rw [← add_div]
      simp only [div_eq_inv_mul,mul_smul,← smul_add,aux]
    let w : Fin 3 → ℝ := ![d/t,a/t,b/t]
    let pt : Fin 3 → Point := ![x,u,v]
    have inn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pt i ∈ ({x,u,v} : Set Point) := by
      intro i _
      fin_cases i <;> simp [pt]
    have bound : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · exact hd.le
      · exact ha
      · exact hb
    have hm := (convex_convexHull ℝ ({x,u,v} : Set Point)).sum_mem
      (w := w) (z := pt) bound (by simpa [Fin.sum_univ_succ,w] using total)
      (fun i h => subset_convexHull ℝ _ (inn i h))
    rw [← combo]
    simpa [w,pt,Fin.sum_univ_succ] using hm
  · intro he
    have h0 : (d/t) • z = (d/t) • x := by
      apply add_left_cancel (a := (a/t+b/t) • x)
      rw [show (a/t+b/t) • x + (d/t) • z = x from he,← add_smul,add_comm,total,one_smul]
    exact different (smul_right_injective Point hd.ne' h0)

/-- Every point of an oriented closed triangle lies in its corner sector. -/
theorem corner_sector (positive : 0 < area x u v)
    (member : z ∈ convexHull ℝ ({x,u,v} : Set Point)) : Sector x u v z := by
  have region : Convex ℝ {w | Sector x u v w} := by
    intro r hr s hs a b ha hb sum
    change Sector x u v r at hr
    change Sector x u v s at hs
    constructor
    · rw [area_affine _ _ _ _ _ _ sum]
      exact add_nonneg (mul_nonneg ha hr.1) (mul_nonneg hb hs.1)
    · rw [flip x v, area_affine _ _ _ _ _ _ sum, flip x r v, flip x s v]
      exact neg_nonneg.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (neg_nonpos.mpr hr.2))
        (mul_nonpos_of_nonneg_of_nonpos hb (neg_nonpos.mpr hs.2)))
  have points : ({x,u,v} : Set Point) ⊆ {w | Sector x u v w} := by
    intro r hr
    rcases hr with rfl | rfl | h
    · exact ⟨by simp,by simp⟩
    · exact ⟨by simp,positive.le⟩
    · have hz : r = v := h
      subst r
      exact ⟨positive.le,by simp⟩
  exact convexHull_min points region member

/-- A point collinear with two others lies between them in some order.
This formulation uses no general position assumptions. -/
theorem between_three (flat : area x y z = 0) :
    x ∈ segment ℝ y z ∨ y ∈ segment ℝ x z ∨ z ∈ segment ℝ x y := by
  by_cases eq : x = y
  · subst y
    exact Or.inl (left_mem_segment ℝ _ _)
  have parametrized : ∃ t : ℝ, z = (1-t) • x + t • y := by
    by_cases ex : y.1 = x.1
    · have ey : y.2 - x.2 ≠ 0 := sub_ne_zero.mpr (fun h => eq (Prod.ext ex.symm h.symm))
      refine ⟨(z.2-x.2)/(y.2-x.2),?_⟩
      unfold area at flat
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul] <;> field_simp <;> first | ring1 | linear_combination -flat
    · have ey := sub_ne_zero.mpr ex
      refine ⟨(z.1-x.1)/(y.1-x.1),?_⟩
      unfold area at flat
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul] <;> field_simp <;> first | ring1 | linear_combination flat
  obtain ⟨t,rfl⟩ := parametrized
  rcases lt_or_ge t 0 with before | nonnegative
  · have pos : 0 < 1-t := by linarith only [before]
    left
    refine ⟨-t/(1-t),1/(1-t),div_nonneg (neg_nonneg.mpr before.le) pos.le,
      (div_pos one_pos pos).le,?_,?_⟩
    · rw [← add_div,show -t+1=1-t by ring,div_self pos.ne']
    · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring
  rcases lt_or_ge 1 t with after | small
  · have pos := lt_trans zero_lt_one after
    right; left
    refine ⟨(t-1)/t,1/t,div_nonneg (sub_nonneg.mpr after.le) pos.le,
      (div_pos one_pos pos).le,?_,?_⟩
    · rw [← add_div,sub_add_cancel,div_self pos.ne']
    · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring
  exact Or.inr (Or.inr ⟨1-t,t,sub_nonneg.mpr small,nonnegative,sub_add_cancel _ _,rfl⟩)

#print axioms Sector.meet
#print axioms corner_sector
#print axioms between_three
end PlaneCharge
