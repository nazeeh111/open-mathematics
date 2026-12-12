import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The certificate for a selected nonsingular triple is expressed in its row basis. -/
noncomputable section
open Matrix
namespace GTZ

abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def energy (x : V) : ℝ := x ⬝ᵥ x
def tr (A : Mat) := A 0 0 + A 1 1 + A 2 2
def second (A : Mat) :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)
def kMat (C : Mat) : Mat := (5 : ℝ) • (1 : Mat) - Cᵀ * C

set_option maxHeartbeats 1600000 in
/-- Cayley--Hamilton in dimension three. -/
theorem cubic (K : Mat) :
    second K • K = tr K • (K * K) - K * (K * K) + K.det • (1 : Mat) :=
  Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j
    all_goals simp [tr, second, det_fin_three, mul_apply, Fin.sum_univ_three, one_apply]
    all_goals ring

theorem energy_nonneg (x : V) : 0 ≤ energy x :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (x i)

theorem form_k (C : Mat) (x : V) :
    x ⬝ᵥ (kMat C *ᵥ x) = 5 * energy x - energy (C *ᵥ x) := by
  simp only [kMat, sub_mulVec, smul_mulVec_assoc, one_mulVec, ← mulVec_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec x Cᵀ,
    vecMul_transpose, energy]

theorem form_cubic (K : Mat) (hK : Kᵀ = K) (x : V) :
    second K * (x ⬝ᵥ (K *ᵥ x)) =
      tr K * energy (K *ᵥ x) - ((K *ᵥ x) ⬝ᵥ (K *ᵥ (K *ᵥ x))) + K.det * energy x :=
  have move : x ᵥ* K = K *ᵥ x := (mulVec_transpose K x).symm.trans
    (congrArg (fun A : Mat => A *ᵥ x) hK)
  by
    simpa only [add_mulVec, sub_mulVec, smul_mulVec_assoc, one_mulVec, ← mulVec_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec x K,
      move, energy] using congrArg (fun A : Mat => x ⬝ᵥ (A *ᵥ x)) (cubic K)

theorem k_symmetric (C : Mat) : (kMat C)ᵀ = kMat C := by
  simp only [kMat, transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_transpose]

/-- A certificate involving only sums of squares, even on the singular boundary. -/
theorem energy_identity (C : Mat) (x : V) :
    second (kMat C) * (5 * energy x - energy (C *ᵥ x)) =
      (tr (kMat C) - 5) * energy (kMat C *ᵥ x) +
      energy (C *ᵥ (kMat C *ᵥ x)) + (kMat C).det * energy x := by
  linarith only [form_cubic (kMat C) (k_symmetric C) x, form_k C (kMat C *ᵥ x),
    congrArg (fun v : ℝ => second (kMat C) * v) (form_k C x)]

theorem energy_bound {C : Mat} (hs : 5 ≤ tr (kMat C))
    (hp : 0 < second (kMat C)) (hd : 0 ≤ (kMat C).det) (x : V) :
    energy (C *ᵥ x) ≤ 5 * energy x :=
  have h : 0 ≤ second (kMat C) * (5 * energy x - energy (C *ᵥ x)) :=
    le_trans (add_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hs) (energy_nonneg (kMat C *ᵥ x)))
        (energy_nonneg (C *ᵥ (kMat C *ᵥ x))))
      (mul_nonneg hd (energy_nonneg x))) (energy_identity C x).symm.le
  sub_nonneg.mp (nonneg_of_mul_nonneg_right h hp)

theorem shift (P : Mat) :
    let K := (5 : ℝ) • (1 : Mat) - P
    tr K = 15 - tr P ∧ second K = 75 - 10 * tr P + second P ∧
    K.det = 125 - 25 * tr P + 5 * second P - P.det := by
  simp [tr, second, det_fin_three, one_apply]
  exact ⟨by ring, by ring, by ring⟩

/-- The two branches of the necessary test in squared-minor coordinates. -/
def Admissible (q a b c : ℝ) : Prop :=
  125 * q - 25 * a + 5 * b - c ≤ 0 ∨ (10 * q ≤ a ∧ 25 * q ≤ b)

theorem trace_lt {q a b c : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ 125*q - 25*a + 5*b - c)
    (ha : a < 10*q ∨ b < 25*q) : a < 10*q :=
  ha.elim id fun hb => by linarith only [hc, hd, hb]

theorem coefficients {C : Mat}
    (hd : 0 ≤ 125 - 25 * tr (Cᵀ * C) + 5 * second (Cᵀ * C) - (Cᵀ * C).det)
    (ha : tr (Cᵀ * C) < 10) :
    5 ≤ tr (kMat C) ∧ 0 < second (kMat C) ∧ 0 ≤ (kMat C).det :=
  have hc : 0 ≤ (Cᵀ * C).det :=
    ((det_mul Cᵀ C).trans (congrArg (fun t : ℝ => t * C.det) (det_transpose C))).symm ▸
      mul_self_nonneg C.det
  have h := shift (Cᵀ * C)
  ⟨h.1.symm ▸ (show (5 : ℝ) ≤ 15 - tr (Cᵀ * C) from by linarith only [ha]),
   h.2.1.symm ▸ (show (0 : ℝ) < 75 - 10 * tr (Cᵀ * C) + second (Cᵀ * C)
     from by linarith only [ha, hd, hc]),
   h.2.2.symm ▸ hd⟩

/-- Applies at arbitrary scale, including equality of the determinant score. -/
theorem score_bound (C : Mat) {q a b c : ℝ} (hq : 0 < q)
    (h₁ : a = q * tr (Cᵀ * C)) (h₂ : b = q * second (Cᵀ * C))
    (h₃ : c = q * (Cᵀ * C).det)
    (hd : 0 ≤ 125*q - 25*a + 5*b - c) (halt : a < 10*q ∨ b < 25*q) (x : V) :
    energy (C *ᵥ x) ≤ 5 * energy x :=
  have hc0 : 0 ≤ (Cᵀ * C).det :=
    ((det_mul Cᵀ C).trans (congrArg (fun t : ℝ => t * C.det) (det_transpose C))).symm ▸
      mul_self_nonneg C.det
  have ha := trace_lt (h₃.symm ▸ mul_nonneg hq.le hc0) hd halt
  have htr : tr (Cᵀ * C) < 10 :=
    lt_of_mul_lt_mul_left (h₁ ▸ ha.trans_eq (mul_comm 10 q)) hq.le
  have aux : 0 ≤ q * (125 - 25 * tr (Cᵀ * C) + 5 * second (Cᵀ * C) - (Cᵀ * C).det) := by
    linarith only [h₁, h₂, h₃, hd]
  have h := coefficients (nonneg_of_mul_nonneg_right aux hq) htr
  energy_bound h.1 h.2.1 h.2.2 x

theorem necessary (C : Mat) {q a b c : ℝ} (hq : 0 < q)
    (h₁ : a = q * tr (Cᵀ * C)) (h₂ : b = q * second (Cᵀ * C))
    (h₃ : c = q * (Cᵀ * C).det) (x : V) (hx : 5 * energy x < energy (C *ᵥ x)) :
    Admissible q a b c :=
  if h : 125 * q - 25 * a + 5 * b - c ≤ 0 then Or.inl h else
  have hno : ¬(a < 10*q ∨ b < 25*q) :=
    fun ha => not_le_of_gt hx (score_bound C hq h₁ h₂ h₃ (le_of_not_ge h) ha x)
  Or.inr ⟨le_of_not_gt fun ha => hno (Or.inl ha), le_of_not_gt fun hb => hno (Or.inr hb)⟩

end GTZ
