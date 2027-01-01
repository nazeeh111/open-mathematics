import Comparison.CapacityChord
import Comparison.Reprice

/-! After one factor K has been removed, the price of using the
same table at capacity K is a product of nonnegative affine functions
with nonnegative slopes. Its convexity needs no differentiability. -/
namespace Prophet58.Capacity
open Encounter.Wait
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 5300

def unitPrice (R μ P K : ℝ) : ℕ → ℝ
  | 0 => μ/R
  | j+1 => unitPrice R μ P K j * (K+(j+1:ℝ)) * (P/(P-(j+1:ℝ))/R)

variable {A B K P R p μ : ℝ} {j : ℕ}

theorem last_pos (r : 0 < R) (u : (j:ℝ)+1 < P) :
    0 ≤ P/(P-(j+1:ℝ))/R := by
  have t := sub_pos.mpr u
  have m : 0 < P := lt_trans (by positivity) u
  positivity

theorem unit_mono (r : 0 < R) (q : 0 ≤ μ) (m : (j:ℝ) < P)
    (a : 0 ≤ A) (b : A ≤ B) :
    0 ≤ unitPrice R μ P A j ∧ unitPrice R μ P A j ≤ unitPrice R μ P B j := by
  induction j with
  | zero =>
    rw [unitPrice,unitPrice]
    exact ⟨div_nonneg q r.le,le_rfl⟩
  | succ j ih =>
    rw [Nat.cast_succ] at m
    obtain ⟨x,y⟩ := ih (by linarith only [m])
    have u := last_pos r m
    rw [unitPrice,unitPrice]
    exact ⟨mul_nonneg (mul_nonneg x (by positivity)) u,
      mul_le_mul_of_nonneg_right
        (mul_le_mul y (by linarith only [b]) (by positivity) (x.trans y)) u⟩

theorem unit_chord (r : 0 < R) (q : 0 ≤ μ) (m : (j:ℝ) < P)
    (a : 0 ≤ A) (b : A ≤ B) (z : 0 ≤ K)
    (l : 0 ≤ p) (u : p ≤ 1) (k : K ≤ atWeight p A B) :
    unitPrice R μ P K j ≤ atWeight p (unitPrice R μ P A j) (unitPrice R μ P B j) := by
  induction j with
  | zero => simp only [unitPrice,atWeight];exact le_of_eq (by ring)
  | succ j ih =>
    rw [Nat.cast_succ] at m
    have e : (j:ℝ) < P := by linarith only [m]
    obtain ⟨x,y⟩ := unit_mono r q e a b
    have f := last_pos r m
    let n := (j:ℝ)+1
    have a₁ : K+n ≤ atWeight p (A+n) (B+n) := by
      unfold atWeight at k ⊢
      linarith only [k]
    have z₁ : 0 ≤ K+n := by unfold n; positivity
    have x₁ := weighted_pos l u x (x.trans y)
    have h := (mul_le_mul (ih e) a₁ z₁ x₁).trans
      (ordered_product l u y (by linarith only [b]))
    have d := mul_le_mul_of_nonneg_right h f
    rw [unitPrice,unitPrice,unitPrice]
    refine d.trans_eq ?_
    unfold atWeight n
    ring

theorem price_identity {r k M : ℕ} (a : j+1 ≤ M) (μ : ℝ) :
    inUnits r k j μ * Dilation.price M (k+1) (j+1) =
      ((k:ℝ)+1) * unitPrice (r+1) μ M (k+1) j := by
  have kp : 0 < (k:ℝ)+1 := by positivity
  have rp : 0 < (r:ℝ)+1 := by positivity
  induction j with
  | zero =>
    have mp : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
    rw [Dilation.quotient_succ (by omega) (by omega),unitPrice]
    unfold inUnits
    simp only [Dilation.price,Dilation.upper,Dilation.lower,Nat.cast_one,Nat.cast_zero,
      Nat.cast_succ,add_zero,sub_zero,pow_one]
    field_simp
    ring
  | succ j ih =>
    have mp : (j:ℝ)+1 < M := by exact_mod_cast (show j+1 < M by omega)
    have d := sub_pos.mpr mp
    have f : inUnits r k (j+1) μ = inUnits r k j μ * (((k:ℝ)+1)/((r:ℝ)+1)) := by
      unfold inUnits
      rw [pow_succ _ (j+1),mul_assoc]
    rw [Dilation.quotient_succ (by omega) (by omega),f,unitPrice,
      mul_mul_mul_comm,ih (by omega)]
    simp only [Nat.cast_succ]
    field_simp
    ring

#print axioms unit_chord
#print axioms price_identity
end
end Prophet58.Capacity
