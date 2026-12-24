import Duals
import RowVolumes

/-!
A recurrence for the sum of orthogonal projections weighted by
squared volumes. It needs only row deletion, including at the two
ranks where the square submatrix argument uses it.
-/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}


def gram (a : ArrayR n m) (x : Vec m) : Vec m :=
  ∑ i, ip (a i) x • a i

def moment (a : ArrayR n m) (k : ℕ) (x : Vec m) : Vec m :=
  ∑ S ∈ level n k, wt a S • pr a S x

theorem gram_symm (a : ArrayR n m) (x y : Vec m) :
    ip (gram a x) y = ip x (gram a y) := by
  unfold gram
  rw [sum_ip,ip_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_ip,ip_smul,ip_comm x,mul_comm]

theorem moment_symm (a : ArrayR n m) (k : ℕ) (x y : Vec m) :
    ip (moment a k x) y = ip x (moment a k y) := by
  unfold moment
  rw [sum_ip,ip_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_ip,ip_smul,pr_swap]

theorem moment_smul (a : ArrayR n m) (k : ℕ) (r : ℝ) (x : Vec m) :
    moment a k (r • x) = r • moment a k x := by
  apply ip_ext
  intro z
  rw [smul_ip,moment_symm,moment_symm _ _ x,smul_ip]

theorem Stable.weighted_dual (h : Stable a t) (hs : S.card ≤ m) (hi : i ∈ S) :
    wt a S • dual a S i = wt a (S.erase i) • pr a (S.erase i) (a i) := by
  rw [h.volume_erase hs hi,dual,smul_smul,mul_assoc,
      mul_inv_cancel₀ (h.proj_pos ((card_erase_lt_of_mem hi).trans_le hs)
        (not_mem_erase _ _)).ne',mul_one]

theorem sum_scale {α : Type*} (s : Finset α) (f : α → ℝ) (x : Vec m) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  apply ip_ext
  intro y
  simp only [sum_ip,smul_ip,sum_mul]

theorem Stable.moment_step (h : Stable a t) {k : ℕ} (hk : k+1 ≤ m) (x : Vec m) :
    mass a (k+1) • x - moment a (k+1) x = moment a k (gram a x) := by
  unfold mass moment
  rw [sum_scale,← sum_sub_distrib]
  let f (S : Sites n) (i : Fin n) := wt a S • (ip (a i) x • pr a S (a i))
  calc
    _ = ∑ S ∈ level n (k+1), ∑ i ∈ S, f (S.erase i) i := by
      apply sum_congr rfl
      intro S hs
      have hS : S.card ≤ m := (in_level.mp hs).trans_le hk
      rw [← smul_sub,h.recover hS,smul_sum]
      apply sum_congr rfl
      intro i hi
      unfold f
      rw [smul_comm (wt a S),h.weighted_dual hS hi,smul_comm]
    _ = _ := by
      rw [move_down]
      apply sum_congr rfl
      intro S _
      unfold gram f
      rw [pr_sum,smul_sum]
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [pr_row a (show i ∈ S by simpa using hi),smul_zero,smul_zero]

theorem Stable.moment_full (h : Stable a t) (x : Vec m) : moment a m x = 0 := by
  apply sum_eq_zero
  intro S hs
  rw [h.proj_full (in_level.mp hs),smul_zero]

theorem Stable.adjugate (h : Stable a t) {k : ℕ} (hk : k+1 = m) (x : Vec m) :
    moment a k (gram a x) = mass a m • x := by
  have b := h.moment_step hk.le x
  rw [hk,h.moment_full,sub_zero] at b
  exact b.symm

theorem Stable.adjugate' (h : Stable a t) {k : ℕ} (hk : k+1 = m) (x : Vec m) :
    gram a (moment a k x) = mass a m • x := by
  apply ip_ext
  intro y
  rw [gram_symm,moment_symm,h.adjugate hk,smul_ip,ip_smul]

theorem Stable.second (h : Stable a t) {k : ℕ} (hk : k+2 = m) (x : Vec m) :
    mass a (k+1) • moment a (k+1) x - moment a (k+1) (moment a (k+1) x) =
      mass a m • moment a k x := by
  have g : k+1+1 = m := hk
  rw [h.moment_step (k := k) (by omega),h.adjugate' g,moment_smul]

/-- The vector used for each one-dimensional complement. -/
def normal (a : ArrayR n m) (S : Sites n) : Vec m :=
  if h : S.card < m then (unit_normal a h).choose else 0

theorem normal_ok (a : ArrayR n m) (hs : S.card < m) :
    Null a S (normal a S) ∧ sq (normal a S) = 1 := by
  rw [normal,dif_pos hs]
  exact (unit_normal a hs).choose_spec

theorem Stable.moment_line (h : Stable a t) {k : ℕ} (hk : k+1 = m) (x : Vec m) :
    moment a k x = ∑ S ∈ level n k, (wt a S * ip x (normal a S)) • normal a S := by
  apply sum_congr rfl
  intro S hs
  have c : S.card + 1 = m := by rw [in_level.mp hs,hk]
  obtain ⟨v,w⟩ := normal_ok (S := S) a (by omega)
  rw [h.line c v w,smul_smul]

end CriticalFrames.Geometry
end
