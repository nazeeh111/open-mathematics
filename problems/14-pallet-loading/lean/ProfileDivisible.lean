import ProfileGroups
import SampleFace

/-! Any triangular width, including remainders away from 0 and ±1.
If the horizontal and vertical counts are multiples of p and r
respectively, a single joint table is sufficient. The resulting
packing needs at most six grids. -/

namespace PalletLoading.Support.Sampling.Progression
open AxisChange Finset Profile

variable {W H a b g p r k l X Y c P : ℕ}

private theorem vertical (ha : 0<a) (hb : 0<b) (u : Upper H b a k P c) :
    k≤P*(H/a) := by
  let n := P*H+1
  have support : FitsInto H b a (H+n*(H/a)) 1 n := by
    intro i j fit
    have hi := Nat.le_mul_of_pos_right i hb
    have hj := (Nat.le_div_iff_mul_le ha).mpr (show j*a≤H by omega)
    rw [mul_one,mul_comm j]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hj)
  have high := u.integral (by decide) support
  apply le_of_not_gt
  intro bad
  have low := Nat.mul_le_mul_right n (show P*(H/a)+1≤k from bad)
  unfold n at high low
  linarith only [high,low,Nat.zero_le c]

private theorem threshold (w : Width W a b g p r)
    (t : RealTable W H b a (r*X) (p*Y)) :
    ∃ c, Upper H b a (p*Y) (g*p) c ∧ p*X≤c := by
  obtain ⟨c,_,f⟩ := t.first
  have pos : (0:ℝ)<r := by exact_mod_cast w.hr
  have s : Supports W b a ((p:ℝ)/r) (((W/b:ℕ):ℝ)+0) := by
    intro i j ij
    have e : (i:ℝ)*r+j*(p:ℝ)≤((g:ℝ)*p)*r := by exact_mod_cast w.support i j ij
    apply le_of_mul_le_mul_right _ pos
    rw [add_zero,add_mul,mul_assoc,div_mul_cancel₀ _ pos.ne',w.long,Nat.cast_mul]
    exact e
  have z := f.along _ 0 (div_nonneg (Nat.cast_nonneg p) pos.le) le_rfl zero_le_one s
  have h := mul_le_mul_of_nonneg_right z pos.le
  rw [mul_assoc,div_mul_cancel₀ _ pos.ne',sub_zero,one_mul,zero_mul,add_zero] at h
  have le : r*X*p≤c*r := by exact_mod_cast h
  refine ⟨c,by rw [← w.long]; exact f.left,?_⟩
  apply Nat.le_of_mul_le_mul_right _ w.hr
  linarith only [le]

private theorem maximum (ha : 0<a) (hb : 0<b) (H m n : ℕ) :
    ∃ A, Three.Valid H a b H A ∧ FitsInto H b a (m*A.1+n*A.2) m n := by
  classical
  let S := (range (H+1) ×ˢ range (H+1)).filter (Three.Valid H a b H)
  have ne : S.Nonempty := ⟨(0,0),by simp [S,Three.Valid]⟩
  obtain ⟨A,mem,best⟩ := exists_max_image S (fun A => m*A.1+n*A.2) ne
  refine ⟨A,(mem_filter.mp mem).2,?_⟩
  intro i j fit
  have left : i≤H := (Nat.le_mul_of_pos_right i hb).trans (by omega)
  have right : j≤H := (Nat.le_mul_of_pos_right j ha).trans (by omega)
  rw [mul_comm i,mul_comm j]
  exact best (i,j) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le left),mem_range.mpr (Nat.lt_succ_of_le right)⟩,
    ⟨left,fit⟩⟩)

theorem Width.height_hull (w : Width W a b g p r)
    (t : RealTable W H b a (r*X) (p*Y)) : Three.Hull H a b H g X Y := by
  obtain ⟨c,u,lo⟩ := threshold w t
  intro m n
  rcases eq_zero_or_pos m with zero|pos
  · have cap := vertical w.ha w.hb u
    have bound : Y≤g*(H/a) := by
      apply Nat.le_of_mul_le_mul_left _ w.hp
      linarith only [cap]
    refine ⟨(0,H/a),⟨Nat.zero_le _,by simpa using Nat.div_mul_le_self H a⟩,?_⟩
    dsimp only
    rw [zero,zero_mul,zero_mul,zero_add,zero_add]
    linarith only [Nat.mul_le_mul_left n bound]
  obtain ⟨A,va,fit⟩ := maximum w.ha w.hb H m n
  refine ⟨A,va,?_⟩
  apply Nat.le_of_mul_le_mul_left _ w.hp
  linarith only [u.integral pos fit,Nat.mul_le_mul_right m lo]

theorem Width.six (w : Width W a b g p r) (h : Three.Hull H a b H g X Y) :
    GridPlan a b W H 6 (p*Y) (r*X) := by
  apply (h.integral w.ha w.hg).six
  · rw [← w.long]
    exact Nat.div_mul_le_self _ _
  · rw [← w.short]
    exact Nat.div_mul_le_self _ _

/-- At every total, the two divisibilities remove the need for any
further inequalities beyond the pure-width support and one table. -/
theorem Width.divisible (w : Width W a b g p r) :
    (RealTable W H b a (r*X) (p*Y) ↔ Three.Hull H a b H g X Y) ∧
    (GridPlan a b W H 6 (p*Y) (r*X) ↔ Three.Hull H a b H g X Y) ∧
    (RealSplit W H a b (p*Y) (r*X) ↔ Three.Hull H a b H g X Y) := by
  have table (s : RealSplit W H a b (p*Y) (r*X)) := (s.tables w.ha w.hb).2
  exact ⟨⟨w.height_hull,fun h => table (w.six h).sound⟩,
    ⟨fun z => w.height_hull (table z.sound),w.six⟩,
    ⟨fun s => w.height_hull (table s),fun h => (w.six h).sound⟩⟩

#print axioms Width.height_hull
#print axioms Width.six
#print axioms Width.divisible
end PalletLoading.Support.Sampling.Progression
