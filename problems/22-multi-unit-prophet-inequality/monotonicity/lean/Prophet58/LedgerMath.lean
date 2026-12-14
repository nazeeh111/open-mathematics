import Prophet58.Ledger
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Interpret the two integer comparisons defining a checked row in real
units. S is a power of two. Subtraction in the radical comparison is
truncated because a nonpositive left side needs no comparison of squares.
-/

namespace Prophet58.Ledger
noncomputable section
open Real

theorem S_pos : (0:ℝ) < S := by norm_num [S]

theorem isolated {c D R B u v : ℕ} (hd : 0 < D) (hv : 0 < v)
    (h : (c*D-S*B)^2*v ≤ (S*R)^2*u) :
    (c:ℝ)/S ≤ ((R:ℝ)*√((u:ℝ)/v)+B)/D := by
  have hs := S_pos
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have h₁ : ((((c*D-S*B:ℕ):ℝ))^2)*(v:ℝ) ≤ ((S:ℝ)*R)^2*u := by
    exact_mod_cast h
  have h₂ : (((c*D-S*B:ℕ):ℝ)) ≤ (S:ℝ)*R*√((u:ℝ)/v) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (by positivity), ← mul_div_assoc,le_div_iff₀ hv']
    exact h₁
  have h₃ : (c:ℝ)*D ≤ ((c*D-S*B:ℕ):ℝ)+(S:ℝ)*B := by
    exact_mod_cast (show c*D ≤ c*D-S*B+S*B by omega)
  rw [div_le_div_iff₀ hs hd']
  linarith only [h₂,h₃]

def cornerValue (l m : ℕ) : ℝ :=
  if l=0 then
    (((1525*m-1030:ℕ):ℝ)*√(((64*m:ℕ):ℝ)/65))/((10000*m:ℕ):ℝ)
  else
    ((A l m:ℝ)*√(((l*m:ℕ):ℝ)/((l+m:ℕ):ℝ))+B l m)/denom l m

theorem corner_le {x : Row} {m : ℕ} (hm : 2 ≤ m) (h : corner x m = true) :
    (x.lower:ℝ)/S ≤ cornerValue x.l m := by
  unfold corner cornerValue at *
  by_cases hl : x.l=0
  · rw [if_pos hl] at h ⊢
    have r := isolated (B := 0) (D := 10000*m) (R := 1525*m-1030)
      (c := x.lower) (u := 64*m) (v := 65) (by omega) (by decide)
      (by simpa only [Nat.mul_zero,Nat.sub_zero,Nat.mul_assoc,decide_eq_true_eq] using h)
    simpa only [Nat.cast_zero,add_zero,Nat.cast_ofNat] using r
  · rw [if_neg hl] at h ⊢
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have h₁ : 0 < x.l := by omega
    have h₂ : 0 < m := by omega
    apply isolated (by unfold denom; positivity) (by omega)
    simpa only [Nat.mul_assoc] using h.2

def rowGap (k M : ℕ) : ℝ := √((k:ℝ)*M/((k:ℝ)+M))/1000

theorem scalar {x : Row} {u v : ℕ} (hv : 0 < v) (hs : x.root + x.bill < x.lower)
    (h : S*S*u ≤ (x.lower-x.root-x.bill)^2*1000000*v) :
    ((x.root:ℝ)+x.bill)/S + √((u:ℝ)/v)/1000 ≤ (x.lower:ℝ)/S := by
  have hS := S_pos
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hm : (S:ℝ)*S*u ≤ (((x.lower-x.root-x.bill:ℕ):ℝ))^2*1000000*v := by
    exact_mod_cast h
  have h₁ : √((u:ℝ)/v) ≤ (((x.lower-x.root-x.bill:ℕ):ℝ))*1000/S := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,div_le_div_iff₀ hv' (sq_pos_of_pos hS)]
    linarith only [hm]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at h₁
  rw [le_div_iff₀ hS] at h₁ ⊢
  rw [add_mul,div_mul_cancel₀ _ hS.ne']
  linarith only [h₁]

theorem budgets {k M K t : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hl : k ≤ K) (hu : M ≤ t) :
    rowGap k M ≤ √(((K*t:ℕ):ℝ)/((K+t:ℕ):ℝ))/1000 := by
  have ha : (k:ℝ) ≤ K := by exact_mod_cast hl
  have hb : (M:ℝ) ≤ t := by exact_mod_cast hu
  have hK : 0 < K := by omega
  unfold rowGap
  push_cast
  apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt _) (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (show (0:ℝ) ≤ (k:ℝ)*K by positivity) (sub_nonneg.mpr hb),
    mul_nonneg (show (0:ℝ) ≤ (M:ℝ)*t by positivity) (sub_nonneg.mpr ha)]

theorem free_budget {k M t : ℕ} (hk : 0 < k) (hu : M ≤ t) :
    rowGap k M ≤ √((t:ℝ)/((1:ℕ):ℝ))/1000 := by
  have hb : (M:ℝ) ≤ t := by exact_mod_cast hu
  unfold rowGap
  rw [Nat.cast_one,div_one]
  apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt _) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr hb),
    show (0:ℝ) ≤ (M:ℝ)*t by positivity]

end
end Prophet58.Ledger
