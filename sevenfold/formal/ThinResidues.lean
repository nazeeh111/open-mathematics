import ThinVertices

namespace Nets.Thin

theorem cast_reduce {a : Nat} (ha : 1<a) (i : Int) :
    (reduce a i : Int) = i%(2*(a:Int)) := by
  unfold reduce
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem reduce_iff {a t : Nat} (ha : 1<a) (ht : t<2*a) (i : Int) :
    reduce a i=t ↔ 2*(a:Int) ∣ (t:Int)-i := by
  rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_of_lt (show (0:Int)≤t by omega) (by omega),← cast_reduce ha]
  omega

theorem seam_iff {a t : Nat} (ha : 1<a) (ht : t<2*a) :
    seam a t ↔ (a:Int) ∣ (t:Int) := by
  simp only [seam,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro (rfl|rfl) <;> simp
  · rintro ⟨k,hk⟩
    have hk0 : 0≤k := by
      apply Classical.byContradiction
      intro no
      have neg := Int.mul_lt_mul_of_pos_left (show k<0 by omega)
        (show 0<(a:Int) by omega)
      rw [Int.mul_zero] at neg
      omega
    have hk2 : k<2 := by
      apply Classical.byContradiction
      intro no
      have h := Int.mul_le_mul_of_nonneg_left (show 2≤k by omega)
        (show 0≤(a:Int) by omega)
      omega
    rcases show k=0 ∨ k=1 by omega with rfl|rfl
    · rw [Int.mul_zero] at hk
      omega
    · rw [Int.mul_one] at hk
      omega

theorem reduce_congr {a : Nat} {u v : Int}
    (h : 2*(a:Int) ∣ u-v) : reduce a u=reduce a v := by
  have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  simp only [reduce,e]

theorem reduce_neg {a : Nat} (ha : 1<a) (i : Int) :
    negAt a (reduce a i) = reduce a (-i) := by
  rw [negAt_eq (reduce_lt ha i)]
  have e := cast_reduce ha (-i)
  have d := cast_reduce ha i
  simp only [Int.neg_emod,Int.dvd_iff_emod_eq_zero] at e
  split at e <;> split <;> omega

end Nets.Thin
