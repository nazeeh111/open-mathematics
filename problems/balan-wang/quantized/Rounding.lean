import ProjectionBase
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring

/-! Exact maximum-coordinate stability, code cells and two branches
at the real critical count. -/
noncomputable section
namespace CriticalFrames.Rounding
open Finset

variable {m n : ℕ}

def BoxLower (A : Rows n m) (t : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m → ∀ u, ∃ i ∈ S, t*sqSize u ≤ (A i u)^2

theorem witness (A : Rows n m) (t : ℝ) (h : BoxLower A t)
    (S : Finset (Fin n)) (hs : m ≤ S.card) (u : Vec m) :
    ∃ i ∈ S, t*sqSize u ≤ (A i u)^2 := by
  obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq hs
  obtain ⟨i,hi,hu⟩ := h T hT u
  exact ⟨i,hTS hi,hu⟩

/-- All admissible squared lower constants for the maximum data norm.
The existential index is equivalent to taking the largest component. -/
theorem box_iff (A : Rows n m) (count : n+1 = 2*m) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x y : Vec m, ∃ i, t * min (sqSize (x-y)) (sqSize (x+y)) ≤
      (|A i x| - |A i y|)^2) ↔ BoxLower A t := by
  classical
  constructor
  · intro h S hs u
    by_cases hpos : 0 < t*sqSize u
    · have hc : Sᶜ.card < m := by rw [card_compl,Fintype.card_fin]; omega
      obtain ⟨v,hv,hz⟩ := large_kernel A Sᶜ hc u
      let x := v+u
      let y := v-u
      have hu : x-y = (2:ℝ) • u := by
        funext i
        simp only [x,y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        ring
      have hw : x+y = (2:ℝ) • v := by
        funext i
        simp only [x,y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        ring
      obtain ⟨i,he⟩ := h x y
      rw [hu,hw,size_smul,size_smul,min_eq_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _)),
          scalar_identity,← map_sub,← map_add,hu,hw,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
          le_min_iff] at he
      refine ⟨i,?_,by nlinarith only [he.1]⟩
      by_contra hni
      have v0 := hz i (mem_compl.mpr hni)
      have h2 := he.2
      rw [v0] at h2
      nlinarith only [h2,hpos]
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨i,hi,(le_of_not_gt hpos).trans (sq_nonneg _)⟩
  · intro h x y
    let S := univ.filter (fun i => (A i (x-y))^2 ≤ (A i (x+y))^2)
    by_cases hs : m ≤ S.card
    · obtain ⟨i,hi,hu⟩ := witness A t h S hs (x-y)
      refine ⟨i,?_⟩
      rw [scalar_identity,← map_sub,← map_add,min_eq_left (mem_filter.mp hi).2]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ht).trans hu
    · have hc : m ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
      obtain ⟨i,hi,hu⟩ := witness A t h Sᶜ hc (x+y)
      have hn : ¬ (A i (x-y))^2 ≤ (A i (x+y))^2 :=
        fun hle => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,hle⟩)
      refine ⟨i,?_⟩
      rw [scalar_identity,← map_sub,← map_add,min_eq_right (le_of_not_ge hn)]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ht).trans hu

/-- Rounding in units of one grid interval. -/
def cell (x : ℝ) : ℤ := ⌊x + 1/2⌋

theorem cell_iff (x : ℝ) (j : ℤ) :
    cell x = j ↔ (j:ℝ)-1/2 ≤ x ∧ x < (j:ℝ)+1/2 := by
  rw [cell,Int.floor_eq_iff]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h,k⟩
    exact ⟨by linarith,by linarith⟩

theorem cell_gap {x y : ℝ} (h : cell x=cell y) : |x-y| < 1 := by
  obtain ⟨a,b⟩ := (cell_iff _ _).mp h
  obtain ⟨c,d⟩ := (cell_iff y (cell y)).mp rfl
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem integer_center (j : ℤ) (t : ℝ) (h : |t| < 1/2) :
    cell (j+t)=j ∧ cell (j-t)=j := by
  have u := abs_lt.mp h
  rw [cell_iff,cell_iff]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem boundary (j : ℤ) :
    cell ((j:ℝ)-1/2) = j ∧ cell ((j:ℝ)+1/2) = j+1 := by
  rw [cell_iff,cell_iff,Int.cast_add,Int.cast_one]
  exact ⟨⟨le_rfl,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem diameter (A : Rows n m) (count : n+1 = 2*m) (t L : ℝ)
    (ht : 0 ≤ t) (hb : BoxLower A t) (x y : Vec m)
    (h : ∀ i, cell (L*|A i x|) = cell (L*|A i y|)) :
    L^2 * (t*min (sqSize (x-y)) (sqSize (x+y))) < 1 := by
  obtain ⟨i,hi⟩ := (box_iff A count t ht).mpr hb x y
  have e := cell_gap (h i)
  rw [← mul_sub] at e
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (sq_nonneg L))
  rw [← mul_pow,← sq_abs]
  nlinarith only [e,abs_nonneg (L*(|A i x|-|A i y|))]

theorem single_lower (a b p q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hp : q ≤ p) :
    q * min a b ≤ min (p*a) (q*b) := by
  apply le_min
  · exact mul_le_mul hp (min_le_left _ _) (le_min ha hb) (hq.trans hp)
  · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hq

theorem code_zero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b < 1/2) :
    cell |a+b| = 0 ∧ cell |a-b| = 0 := by
  have t : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [cell_iff,cell_iff,Int.cast_zero,abs_of_nonneg (add_nonneg ha hb)]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith [abs_nonneg (a-b)],by linarith⟩⟩

theorem code_one (a b : ℝ) (ha : 3/4 ≤ a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (hv : b ≤ 1/4) :
    cell |a+b| = 1 ∧ cell |a-b| = 1 := by
  rw [cell_iff,cell_iff,Int.cast_one,abs_of_nonneg (show 0 ≤ a+b by linarith),
      abs_of_nonneg (show 0 ≤ a-b by linarith)]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem same_center (x y : ℝ) (j : ℤ) (h : cell (x-y)=j) (k : cell (x+y)=j) :
    |x-(j:ℝ)| ≤ 1/2-y := by
  obtain ⟨a,_⟩ := (cell_iff _ _).mp h
  obtain ⟨_,b⟩ := (cell_iff _ _).mp k
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A cell centered near a half-integer has little room on one side. -/
theorem half_obstruction (x y : ℝ) (j : ℤ)
    (h : cell (x-y) = cell (x+y)) : y ≤ |x-((j:ℝ)+1/2)| := by
  have b := same_center x y _ h rfl
  have e := abs_le.mp b
  rcases le_or_gt (cell (x+y)) j with hi|hi
  · have c : (cell (x+y):ℝ) ≤ j := Int.cast_le.mpr hi
    exact le_trans (by linarith : y ≤ -(x-((j:ℝ)+1/2))) (neg_le_abs _)
  · have c : (j:ℝ)+1 ≤ cell (x+y) := by
      rw [← Int.cast_one (R:=ℝ),← Int.cast_add]
      exact Int.cast_le.mpr hi
    exact le_trans (by linarith : y ≤ x-((j:ℝ)+1/2)) (le_abs_self _)

theorem loss_of_precision (d r s : ℝ) (h : d ≤ r+s) : d/2 ≤ max r s := by
  have e := le_max_left r s
  have f := le_max_right r s
  linarith only [h,e,f]

theorem sensor_seventeen :
    cell ((1826000:ℝ) - 1023/2048) = 1826000 ∧
    cell ((1826000:ℝ) + 1023/2048) = 1826000 := by
  rw [cell_iff,cell_iff]
  norm_num

end CriticalFrames.Rounding
end
#print axioms CriticalFrames.Rounding.witness
#print axioms CriticalFrames.Rounding.box_iff
#print axioms CriticalFrames.Rounding.cell_iff
#print axioms CriticalFrames.Rounding.cell_gap
#print axioms CriticalFrames.Rounding.integer_center
#print axioms CriticalFrames.Rounding.boundary
#print axioms CriticalFrames.Rounding.diameter
#print axioms CriticalFrames.Rounding.single_lower
#print axioms CriticalFrames.Rounding.code_zero
#print axioms CriticalFrames.Rounding.code_one
#print axioms CriticalFrames.Rounding.same_center
#print axioms CriticalFrames.Rounding.half_obstruction
#print axioms CriticalFrames.Rounding.loss_of_precision
#print axioms CriticalFrames.Rounding.sensor_seventeen
