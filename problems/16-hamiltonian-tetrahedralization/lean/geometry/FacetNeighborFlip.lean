import PolytopeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace PolytopeGeometry.FacetNeighborFlip

/-- A common point with strictly positive barycentric coordinates in the
segment pq and the triangle abc, expressed coordinatewise in real space. -/
def StrictCross (p q a b c : Space) : Prop :=
  ∃ x y r s t : ℝ, 0 < x ∧ 0 < y ∧ 0 < r ∧ 0 < s ∧ 0 < t ∧
    x+y=1 ∧ r+s+t=1 ∧ ∀ i, x*p i+y*q i = r*a i+s*b i+t*c i

private theorem coefficient {P : Fin 4 → Space} (hi : AffineIndependent ℝ P)
    {a b c d : ℝ} (hs : a+b+c+d=0)
    (hcoord : ∀ i, a*P 0 i+b*P 1 i+c*P 2 i+d*P 3 i=0) : c=0 := by
  let w : Fin 4 → ℝ := ![a,b,c,d]
  have hw : ∑ j ∈ Finset.univ, w j = 0 := by
    simpa [w, Fin.sum_univ_succ, add_assoc] using hs
  have hz : ∑ j ∈ Finset.univ, w j • P j = 0 := by
    funext i
    simpa [w, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using hcoord i
  exact hi.eq_zero_of_sum_eq_zero hw hz 2 (Finset.mem_univ _)

/-- In the affine basis (Aᵢ,Aⱼ,Aₖ,Qⱼ), Qᵢ has coordinates
(s,t,k,v). The sign of k determines exactly which of the two strict
segment/triangle crossings occurs. -/
theorem crossing_signs {P : Fin 4 → Space} (hi : AffineIndependent ℝ P)
    {Q : Space} {s t k v : ℝ} (hs : s<0) (ht : 0<t) (hv : 0<v)
    (sum : s+t+k+v=1) (coord : ∀ i, Q i=s*P 0 i+t*P 1 i+k*P 2 i+v*P 3 i) :
    (StrictCross (P 1) (P 3) Q (P 0) (P 2) ↔ k<0) ∧
    (StrictCross Q (P 0) (P 1) (P 2) (P 3) ↔ 0<k) := by
  constructor
  · constructor
    · rintro ⟨x,y,r,a,b,_,_,hr,_,hb,hxy,hra,h⟩
      have hk : r*k+b=0 := coefficient (P:=P) hi
        (a:=r*s+a) (b:=r*t-x) (c:=r*k+b) (d:=r*v-y)
        (by linear_combination r*sum + hra - hxy) (by
          intro i
          have e := h i
          rw [coord i] at e
          linear_combination -e)
      by_contra hn
      have := mul_nonneg hr.le (le_of_not_gt hn)
      linarith
    · intro hk
      have hd : 0 < t+v := add_pos ht hv
      refine ⟨t/(t+v),v/(t+v),1/(t+v),(-s)/(t+v),(-k)/(t+v),
        div_pos ht hd,div_pos hv hd,one_div_pos.mpr hd,
        div_pos (neg_pos.mpr hs) hd, div_pos (neg_pos.mpr hk) hd,?_,?_,?_⟩
      · field_simp [hd.ne']
      · field_simp [hd.ne']
        linarith
      · intro i
        rw [coord i]
        field_simp [hd.ne']
        ring
  · constructor
    · rintro ⟨x,y,r,a,b,hx,_,_,ha,_,hxy,hrab,h⟩
      have hk : x*k-a=0 := coefficient (P:=P) hi
        (a:=x*s+y) (b:=x*t-r) (c:=x*k-a) (d:=x*v-b)
        (by linear_combination x*sum + hxy - hrab) (by
          intro i
          have e := h i
          rw [coord i] at e
          linear_combination e)
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hn)
      linarith
    · intro hk
      have hd : 0 < 1-s := by linarith
      refine ⟨1/(1-s),(-s)/(1-s),t/(1-s),k/(1-s),v/(1-s),
        one_div_pos.mpr hd,div_pos (neg_pos.mpr hs) hd,div_pos ht hd,
        div_pos hk hd,div_pos hv hd,?_,?_,?_⟩
      · field_simp [hd.ne']
        ring
      · field_simp [hd.ne']
        linarith
      · intro i
        rw [coord i]
        field_simp [hd.ne']
        ring

theorem exactly_one {P : Fin 4 → Space} (hi : AffineIndependent ℝ P)
    {Q : Space} {s t k v : ℝ} (hs : s<0) (ht : 0<t) (hv : 0<v) (nonzero : k ≠ 0)
    (sum : s+t+k+v=1) (coord : ∀ i, Q i=s*P 0 i+t*P 1 i+k*P 2 i+v*P 3 i) :
    let forward := StrictCross (P 1) (P 3) Q (P 0) (P 2)
    let backward := StrictCross Q (P 0) (P 1) (P 2) (P 3)
    (forward ∧ ¬backward) ∨ (backward ∧ ¬forward) := by
  dsimp only
  obtain ⟨hf,hb⟩ := crossing_signs hi hs ht hv sum coord
  rw [hf,hb]
  rcases lt_or_gt_of_ne nonzero with h | h
  · exact Or.inl ⟨h,not_lt_of_gt h⟩
  · exact Or.inr ⟨h,not_lt_of_gt h⟩

#print axioms crossing_signs
#print axioms exactly_one
end PolytopeGeometry.FacetNeighborFlip
