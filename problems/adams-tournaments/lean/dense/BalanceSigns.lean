import ScaleCut
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Exact sign certificates for the two seven-part constructions.
The coefficients in weights₀ and weights₁ are sᵢsⱼHᵢⱼ.
Both true and approximate factors are expressed in units of 10⁻¹².
-/
namespace Adam.GapPair
noncomputable section
open Finset Adam.ScaleCut

abbrev Vector7 := Fin 7 → ℝ
abbrev Array7 := Fin 7 → Vector7
def sizes : Vector7 := ![31, 12, 1, 12, 12, 1, 31]
def unit : ℝ := 10^24
def err : ℝ := 10^16
def target (i : Fin 7) : ℝ := 100 * sizes i * unit

structure Scaling (W : Array7) (A B : Vector7) : Prop where
  pa : ∀ i, 0 < A i
  pb : ∀ i, 0 < B i
  row : ∀ i, ∑ j, W i j * (A i * B j) = target i
  col : ∀ j, ∑ i, W i j * (A i * B j) = target j

structure Check (W : Array7) (a b : Vector7) : Prop where
  nonneg : ∀ i j, 0 ≤ W i j
  pa : ∀ i, 0 < a i
  row : ∀ i, |target i - ∑ j, W i j * (a i * b j)| ≤ err
  col : ∀ j, |target j - ∑ i, W i j * (a i * b j)| ≤ err

lemma pin {W : Array7} {A B a b : Vector7}
    (h : Scaling W A B) (r : Check W a b) (i j : Fin 7) :
    |W i j * (A i * B j) - W i j * (a i * b j)| ≤ 14 * err := by
  have h₁ := scaling_bound W A a B b err (by unfold err; positivity)
    r.nonneg r.pa h.pb
  have hr (u : Fin 7) :
      |∑ v, (W u v * (A u * B v) - W u v * (a u * b v))| ≤ err := by
    rw [sum_sub_distrib, h.row u]
    exact r.row u
  have hc (v : Fin 7) :
      |∑ u, (W u v * (A u * B v) - W u v * (a u * b v))| ≤ err := by
    rw [sum_sub_distrib, h.col v]
    exact r.col v
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (7:ℝ) + 7 = 14 by norm_num] using
    h₁ hr hc i j

def weights₀ : Array7 :=
  ![![961, 744, 62, 0, 0, 62, 1922],
    ![0, 144, 24, 288, 0, 0, 744],
    ![0, 0, 1, 24, 24, 0, 62],
    ![744, 0, 0, 144, 288, 24, 0],
    ![744, 288, 0, 0, 144, 24, 0],
    ![0, 24, 2, 0, 0, 1, 62],
    ![0, 0, 0, 744, 744, 0, 961]]
def a₀ : Vector7 :=
  ![731615480245, 1267850805669, 1255436320807, 718673092594,
    653022661019, 1255147451617, 1795881164264]
def b₀ : Vector7 :=
  ![1798535985345, 1269725048305, 1257002915097, 653988013494,
    719735495004, 1257292211317, 732697015171]

set_option maxHeartbeats 7000000 in
lemma check₀ : Check weights₀ a₀ b₀ := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weights₀]
  · intro i
    fin_cases i <;> norm_num [a₀]
  · intro i
    fin_cases i <;>
      norm_num [weights₀, a₀, b₀, target, sizes, err, unit, Fin.sum_univ_succ, abs_le]
  · intro j
    fin_cases j <;>
      norm_num [weights₀, a₀, b₀, target, sizes, err, unit, Fin.sum_univ_succ, abs_le]

def weights₁ : Array7 :=
  ![![961, 744, 62, 0, 0, 62, 1922],
    ![0, 144, 24, 288, 144, 0, 600],
    ![0, 0, 1, 24, 24, 0, 62],
    ![744, 0, 0, 144, 288, 24, 0],
    ![744, 144, 0, 0, 144, 24, 144],
    ![0, 24, 2, 0, 0, 1, 62],
    ![0, 144, 0, 744, 600, 0, 961]]
def a₁ : Vector7 :=
  ![762748811438, 1251559158836, 1183260526801, 735312598573,
    713654367635, 1301378291577, 1643164190052]
def b₁ : Vector7 :=
  ![1711730237678, 1073033728439, 1232834881936, 698793112443,
    795198304840, 1199515226145, 764896985672]

set_option maxHeartbeats 7000000 in
lemma check₁ : Check weights₁ a₁ b₁ := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weights₁]
  · intro i
    fin_cases i <;> norm_num [a₁]
  · intro i
    fin_cases i <;>
      norm_num [weights₁, a₁, b₁, target, sizes, err, unit, Fin.sum_univ_succ, abs_le]
  · intro j
    fin_cases j <;>
      norm_num [weights₁, a₁, b₁, target, sizes, err, unit, Fin.sum_univ_succ, abs_le]

/- The product on the missing orientation is determined by the other three
entries of a two-by-two rectangle. The inequality avoids all divisions. -/
lemma score_pos {A B : Vector7} (h : Scaling weights₀ A B) :
    unit < 2000 * (A 2 * B 5 - A 5 * B 2) := by
  have p := abs_le.mp (pin h check₀ 2 2) |>.1
  have q := abs_le.mp (pin h check₀ 5 5) |>.1
  have r := abs_le.mp (pin h check₀ 5 2) |>.2
  rw [show weights₀ 2 2 = 1 from rfl, show a₀ 2 = 1255436320807 from rfl,
      show b₀ 2 = 1257002915097 from rfl] at p
  rw [show weights₀ 5 5 = 1 from rfl, show a₀ 5 = 1255147451617 from rfl,
      show b₀ 5 = 1257292211317 from rfl] at q
  rw [show weights₀ 5 2 = 2 from rfl, show a₀ 5 = 1255147451617 from rfl,
      show b₀ 2 = 1257002915097 from rfl] at r
  norm_num [err] at p q r
  have h₁ := mul_nonneg (h.pa 2).le (h.pb 2).le
  have h₂ := mul_nonneg (h.pa 5).le (h.pb 2).le
  have product : A 2 * B 2 * (A 5 * B 5) = A 2 * B 5 * (A 5 * B 2) := by ring
  by_contra! hn
  unfold unit at hn
  have p' : 1578086974973051475523279 ≤ A 2 * B 2 := by linarith only [p]
  have q' : 1578086974972435197349589 ≤ A 5 * B 5 := by linarith only [q]
  have r' : A 5 * B 2 ≤ 1577724075559139766361849 := by linarith only [r]
  have t' : A 2 * B 5 ≤ 1578224075559139766361849 := by linarith only [hn, r']
  have lower := mul_le_mul p' q' (by norm_num) h₁
  have upper := mul_le_mul t' r' h₂ (by norm_num)
  linarith only [lower, upper, product]

lemma score_neg {A B : Vector7} (h : Scaling weights₁ A B) :
    6 * (A 2 * B 5 - A 5 * B 2) < -unit := by
  have p := abs_le.mp (pin h check₁ 2 2) |>.2
  have q := abs_le.mp (pin h check₁ 5 5) |>.2
  have r := abs_le.mp (pin h check₁ 5 2) |>.1
  rw [show weights₁ 2 2 = 1 from rfl, show a₁ 2 = 1183260526801 from rfl,
      show b₁ 2 = 1232834881936 from rfl] at p
  rw [show weights₁ 5 5 = 1 from rfl, show a₁ 5 = 1301378291577 from rfl,
      show b₁ 5 = 1199515226145 from rfl] at q
  rw [show weights₁ 5 2 = 2 from rfl, show a₁ 5 = 1301378291577 from rfl,
      show b₁ 2 = 1232834881936 from rfl] at r
  norm_num [err] at p q r
  have h₁ := mul_nonneg (h.pa 5).le (h.pb 5).le
  have h₂ := mul_nonneg (h.pa 2).le (h.pb 5).le
  have product : A 2 * B 2 * (A 5 * B 5) = A 2 * B 5 * (A 5 * B 2) := by ring
  by_contra! hn
  unfold unit at hn
  have p' : A 2 * B 2 ≤ 1458764991858239998766736 := by linarith only [p]
  have q' : A 5 * B 5 ≤ 1561023215721178903680665 := by linarith only [q]
  have r' : 1604384482450404178253072 ≤ A 5 * B 2 := by linarith only [r]
  have t' : 1437717815783737511586405 ≤ A 2 * B 5 := by linarith only [hn, r']
  have upper := mul_le_mul p' q' h₁ (by norm_num)
  have lower := mul_le_mul t' r' (by norm_num) h₂
  linarith only [lower, upper, product]

end
end Adam.GapPair
