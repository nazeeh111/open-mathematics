import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! The common-two-column Grassmann–Plücker relation for the affine
homogeneous lifts of six points in real three-space. No nondegeneracy or
general-position assumption is required. -/
namespace SharedPairMinors
abbrev Point := Fin 3 → ℝ

def scalarTriple (u v w : Point) : ℝ :=
  (u 1*v 2-u 2*v 1)*w 0 + (u 2*v 0-u 0*v 2)*w 1 + (u 0*v 1-u 1*v 0)*w 2

/-- Positively oriented sixfold tetrahedral volume. -/
def bracket (p q a b : Point) := scalarTriple (q-p) (a-p) (b-p)

private theorem relative (u a b c d : Point) :
    scalarTriple u a b * scalarTriple u c d -
    scalarTriple u a c * scalarTriple u b d +
    scalarTriple u a d * scalarTriple u b c = 0 := by
  unfold scalarTriple
  ring

theorem plucker (p q a b c d : Point) :
    bracket p q a b * bracket p q c d -
    bracket p q a c * bracket p q b d +
    bracket p q a d * bracket p q b c = 0 :=
  relative (q-p) (a-p) (b-p) (c-p) (d-p)

theorem swap_first (p q a b : Point) : bracket q p a b = -bracket p q a b := by
  simp only [bracket,scalarTriple,Pi.sub_apply]
  ring

theorem swap_middle (p q a b : Point) : bracket p a q b = -bracket p q a b := by
  simp only [bracket,scalarTriple,Pi.sub_apply]
  ring

theorem swap_last (p q a b : Point) : bracket p q b a = -bracket p q a b := by
  simp only [bracket,scalarTriple,Pi.sub_apply]
  ring

/-- Three nonnegative signed summands have no strictly positive member.
The same statement holds with all three signs reversed. -/
theorem sign_alternative {a b c : ℝ} (h : a-b+c=0) :
    (a=0 ∧ b=0 ∧ c=0) ∨
    ((a<0 ∨ 0<b ∨ c<0) ∧ (0<a ∨ b<0 ∨ 0<c)) := by
  by_cases z : a=0 ∧ b=0 ∧ c=0
  · exact Or.inl z
  · right
    constructor <;> by_contra hn <;> push_neg at hn <;>
      exact z ⟨by linarith, by linarith, by linarith⟩

#print axioms plucker
#print axioms swap_first
#print axioms swap_middle
#print axioms swap_last
#print axioms sign_alternative
/-- Boundary signs for the capped octahedral disk imply that at least one
of its three prescribed flip tests is strict. The labels follow abcABCxyzk;
the two unforced quantities may vanish. -/
theorem forced_flip_signs (a b c A B C z k : Point)
    (hABzk : 0 < bracket A B z k)
    (haABC : 0 < bracket a A B C)
    (haABk : 0 < bracket a A B k)
    (haBCk : 0 < bracket a B C k)
    (habcA : 0 < bracket a b c A)
    (habcB : 0 < bracket a b c B)
    (habcC : 0 < bracket a b c C)
    (habcz : 0 < bracket a b c z)
    (hacAB : bracket a c A B < 0)
    (hacBC : 0 < bracket a c B C)
    (hacCz : 0 < bracket a c C z)
    (hbABC : 0 < bracket b A B C)
    (hbABk : 0 < bracket b A B k)
    (hbACk : bracket b A C k < 0)
    (hbcAB : bracket b c A B < 0)
    (hbcAC : bracket b c A C < 0)
    (hbcCz : bracket b c C z < 0)
    (hcABz : 0 < bracket c A B z)
    : bracket a B z k < 0 ∨ 0 < bracket b A z k ∨
      (0 < bracket c B z k ∧ bracket c A z k < 0) := by
  by_cases ha : bracket a B z k < 0
  · exact Or.inl ha
  by_cases hb : 0 < bracket b A z k
  · exact Or.inr (Or.inl hb)
  have haBzk := le_of_not_gt ha
  have hbAzk := le_of_not_gt hb
  have hacBz : 0 < bracket a c B z := by
    by_contra! hn
    have rel := plucker a c b B C z
    rw [swap_middle a b c B,
      swap_middle a b c C,
      swap_middle a b c z] at rel
    linarith only [rel, mul_pos habcB hacCz,
      mul_nonneg habcC.le (neg_nonneg.mpr hn),
      mul_pos habcz hacBC]
  have hacBk : 0 < bracket a c B k := by
    by_contra! hn
    have rel := plucker a B c A C k
    rw [swap_middle a c B A,
      swap_last a c A B,
      swap_middle a c B C,
      swap_middle a A B k,
      swap_middle a c B k,
      swap_middle a A B C] at rel
    linarith only [rel, mul_pos (neg_pos.mpr hacAB) haBCk,
      mul_pos hacBC haABk,
      mul_nonneg (neg_nonneg.mpr hn) haABC.le]
  have hbcAz : bracket b c A z < 0 := by
    by_contra! hn
    have rel := plucker b c a A C z
    rw [swap_middle b a c A,
      swap_first a b c A,
      swap_middle b a c C,
      swap_first a b c C,
      swap_middle b a c z,
      swap_first a b c z] at rel
    linarith only [rel, mul_pos habcA (neg_pos.mpr hbcCz),
      mul_nonneg habcC.le hn,
      mul_pos habcz (neg_pos.mpr hbcAC)]
  have hbcAk : bracket b c A k < 0 := by
    by_contra! hn
    have rel := plucker b A c B C k
    rw [swap_middle b c A B,
      swap_middle b c A C,
      swap_middle b c A k] at rel
    linarith only [rel, mul_pos (neg_pos.mpr hbcAB) (neg_pos.mpr hbACk),
      mul_pos (neg_pos.mpr hbcAC) hbABk,
      mul_nonneg hn hbABC.le]
  have hbABz : 0 < bracket b A B z := by
    by_contra! hn
    have rel := plucker b A c B z k
    rw [swap_middle b c A B,
      swap_middle b c A z,
      swap_middle b c A k] at rel
    linarith only [rel, mul_nonneg (neg_pos.mpr hbcAB).le (neg_nonneg.mpr hbAzk),
      mul_pos (neg_pos.mpr hbcAz) hbABk,
      mul_nonneg (neg_pos.mpr hbcAk).le (neg_nonneg.mpr hn)]
  have hcAzk : bracket c A z k < 0 := by
    by_contra! hn
    have rel := plucker A z b c B k
    rw [swap_middle A b z c,
      swap_first b A z c,
      swap_last b A c z,
      swap_middle b c A z,
      swap_middle A B z k,
      swap_middle A b z B,
      swap_first b A z B,
      swap_last b A B z,
      swap_middle A c z k,
      swap_first c A z k,
      swap_middle A b z k,
      swap_first b A z k,
      swap_middle A c z B,
      swap_first c A z B,
      swap_last c A B z] at rel
    linarith only [rel, mul_pos (neg_pos.mpr hbcAz) hABzk,
      mul_nonneg hbABz.le hn,
      mul_nonneg (neg_nonneg.mpr hbAzk) hcABz.le]
  have haABz : 0 < bracket a A B z := by
    by_contra! hn
    have rel := plucker a B c A z k
    rw [swap_middle a c B A,
      swap_last a c A B,
      swap_middle a c B z,
      swap_middle a A B k,
      swap_middle a c B k,
      swap_middle a A B z] at rel
    linarith only [rel, mul_nonneg (neg_pos.mpr hacAB).le haBzk,
      mul_pos hacBz haABk,
      mul_nonneg hacBk.le (neg_nonneg.mpr hn)]
  have hcBzk : 0 < bracket c B z k := by
    by_contra! hn
    have rel := plucker B z a c A k
    rw [swap_middle B a z c,
      swap_first a B z c,
      swap_last a B c z,
      swap_middle a c B z,
      swap_middle B A z k,
      swap_first A B z k,
      swap_middle B a z A,
      swap_first a B z A,
      swap_last a B A z,
      swap_middle a A B z,
      swap_middle B c z k,
      swap_first c B z k,
      swap_middle B a z k,
      swap_first a B z k,
      swap_middle B c z A,
      swap_first c B z A,
      swap_last c B A z,
      swap_middle c A B z] at rel
    linarith only [rel, mul_pos hacBz hABzk,
      mul_nonneg haABz.le (neg_nonneg.mpr hn),
      mul_nonneg haBzk hcABz.le]
  exact Or.inr (Or.inr ⟨hcBzk,hcAzk⟩)

#print axioms forced_flip_signs
end SharedPairMinors
