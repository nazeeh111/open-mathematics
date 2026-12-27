import Restoration

/-!
Distance moments for sampling with a reciprocal volume weight.
The function f is positive and multiplicative on positive inputs.
For power b use f(u) = u^(b/2) on squared lengths and squared volumes.
We use sums before division by the common sampling mass.
-/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m k : ℕ} {a : ArrayR n m} {t c : ℝ} {S : Sites n}

/-- A tight frame of squared scale c. -/
def TightAt (a : ArrayR n m) (c : ℝ) : Prop :=
  ∀ x : Vec m, (∑ i, ip (a i) x ^ 2) = c * sq x

theorem TightAt.total (g : TightAt a c) : (∑ i, sq (a i)) = (m : ℝ) * c := by
  let e (j : Fin m) : Vec m := fun k => if k = j then 1 else 0
  have coord (x : Vec m) (j : Fin m) : ip x (e j) = x j := by
    simp [e,ip]
  have unit (j : Fin m) : sq (e j) = 1 := by
    rw [sq,coord]
    simp [e]
  simp only [sq_sum]
  rw [sum_comm]
  have single (j : Fin m) : (∑ i, (a i j)^2) = c := by
    simpa only [coord,unit,mul_one] using g (e j)
  simp [single]

theorem Stable.tight_project (h : Stable a t) (g : TightAt a c)
    (hs : S.card ≤ m) :
    (∑ i, sq (pr a S (a i))) = ((m : ℝ) - (S.card : ℝ)) * c := by
  induction S using Finset.induction_on with
  | empty =>
    have base (i : Fin n) : pr a ∅ (a i) = a i :=
      pr_fix (fun _ hmem => False.elim (not_mem_empty _ hmem))
    simpa only [base,card_empty,Nat.cast_zero,sub_zero] using
      (show (∑ i, sq (pr a ∅ (a i))) = (m : ℝ) * c by
        simp only [base]; exact g.total)
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at hs
    have lt : S.card < m := by omega
    have step := ih lt.le
    have pos := h.proj_pos lt hi
    apply mul_left_cancel₀ pos.ne'
    rw [mul_sum]
    have eq (j : Fin n) := h.swap_product lt hi j
    simp_rw [eq,pr_ip _ (pr_null a S (a i))]
    rw [sum_sub_distrib,← mul_sum,step,g,card_insert_of_not_mem hi]
    push_cast
    ring

structure PowerLaw (f : ℝ → ℝ) : Prop where
  pos : ∀ u : ℝ, 0 < u → 0 < f u
  prod : ∀ u v : ℝ, 0 < u → 0 < v → f (u*v) = f u * f v

variable {f : ℝ → ℝ}

/-- Extension with a test function on the squared added length. -/
theorem Stable.deletion_test (h : Stable a t) (hf : PowerLaw f)
    (hk : k+1 ≤ m) (test : ℝ → ℝ) :
    (∑ J ∈ level n (k+1), ∑ i ∈ J,
      (f (rowDistSq a J i) / f (wt a J)) * test (rowDistSq a J i)) =
      ∑ H ∈ level n k, (f (wt a H))⁻¹ *
        ∑ i ∈ Hᶜ, test (sq (pr a H (a i))) := by
  let w (H : Sites n) (i : Fin n) := (f (wt a H))⁻¹ * test (sq (pr a H (a i)))
  calc
    _ = ∑ J ∈ level n (k+1), ∑ i ∈ J, w (J.erase i) i := by
      apply sum_congr rfl
      intro J hj
      have hs : J.card ≤ m := (in_level.mp hj).trans_le hk
      apply sum_congr rfl
      intro i hi
      have lt := (card_erase_lt_of_mem hi).trans_le hs
      have p := h.proj_pos lt (not_mem_erase i J)
      unfold w rowDistSq
      rw [h.volume_erase hs hi,hf.prod _ _ (h.weight_pos lt.le) p,div_eq_mul_inv,
        mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (hf.pos _ p).ne',one_mul]
    _ = _ := by
      rw [move_down]
      simp only [w,mul_sum]

/-- The two distance moments used to pass a lower ratio to higher levels. -/
theorem Stable.deletion_moments (h : Stable a t) (g : TightAt a c)
    (hf : PowerLaw f) (hk : k+1 ≤ m) :
    let W := ∑ H ∈ level n k, (f (wt a H))⁻¹
    (∑ J ∈ level n (k+1), ∑ i ∈ J, f (rowDistSq a J i) / f (wt a J)) =
      ((n-k : ℕ) : ℝ) * W ∧
    (∑ J ∈ level n (k+1), ∑ i ∈ J,
      (f (rowDistSq a J i) / f (wt a J)) * rowDistSq a J i) =
      (((m : ℝ) - (k : ℝ)) * c) * W := by
  dsimp only
  constructor
  · have e := h.deletion_test hf hk (fun _ => 1)
    simp only [mul_one] at e
    rw [e,mul_sum]
    apply sum_congr rfl
    intro H hh
    rw [sum_const,card_compl,Fintype.card_fin,in_level.mp hh,nsmul_eq_mul,mul_one,mul_comm]
  · rw [h.deletion_test hf hk (fun x => x),mul_sum]
    apply sum_congr rfl
    intro H hh
    have he := in_level.mp hh
    have all : (∑ i ∈ Hᶜ, sq (pr a H (a i))) = ∑ i, sq (pr a H (a i)) := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [pr_row a (show i ∈ H by simpa using hi),sq_zero]
    rw [all,h.tight_project g (he.trans_le (by omega)),he,mul_comm]

#print axioms CriticalFrames.Geometry.Stable.tight_project
#print axioms CriticalFrames.Geometry.Stable.deletion_test
#print axioms CriticalFrames.Geometry.Stable.deletion_moments
end CriticalFrames.Geometry
end
