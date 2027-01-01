import Comparison.RootGuard
import Comparison.CrossSection

/-! Clear denominators before comparing the powers. A supplied integer
is only a candidate root. The direction of rounding follows from the
power comparison in the checker. -/
namespace Prophet58.Encounter.Wait.Integer
set_option maxHeartbeats 5200000
set_option maxRecDepth 6000

def goodRoot (n : ℕ) (Z S A B z u v : ℤ) : Bool :=
  decide (0 ≤ A ∧ 0 ≤ z ∧ A*Z^n ≤ B*z^n ∧
    S*((B-((n:ℤ)+1)*A)*Z+n*A*z) ≤ (u-v)*B*Z)

def guard (n : ℕ) (Z S P T t i z u v : ℤ) : Bool :=
  goodRoot n Z S (min (T*P*S) (t*P*S-i*u*T)) (T*P*S) z u v

def charge (j : ℕ) (Z S E K μ A R z : ℤ) : Bool :=
  decide (0 ≤ z ∧ K*A*S*Z^j ≤ μ*((j:ℤ)+1)*z^j*E ∧
    μ*j*z^(j+1)*E ≤ R*S*Z^(j+1))

variable {n j : ℕ} {Z S T t P i E z u v A B R K μ : ℤ}

theorem root {δ τ : ℝ} (zp : 0 < (Z:ℝ)) (sp : 0 < (S:ℝ)) (bp : 0 < (B:ℝ))
    (low : (A:ℝ)/B ≤ τ-δ*(u/S)) (h : goodRoot n Z S A B z u v = true) :
    direction (n+1) τ δ 1 (u/S) (v/S) := by
  rw [goodRoot,decide_eq_true_eq] at h
  obtain ⟨a,b,d,c⟩ := h
  have ap : 0 ≤ (A:ℝ) := by exact_mod_cast a
  have p : 0 ≤ (z:ℝ) := by exact_mod_cast b
  apply root_guard (a:=(A:ℝ)/B) (z:=(z:ℝ)/Z) n zero_le_one
    (div_nonneg ap bp.le) (div_nonneg p zp.le)
  · rw [div_pow,div_le_div_iff₀ bp (pow_pos zp _),mul_comm _ (B:ℝ)]
    exact_mod_cast d
  · simpa only [one_mul,mul_one] using low
  have q := (Int.cast_le (R:=ℝ)).mpr c
  push_cast at q
  field_simp
  rw [div_le_div_iff₀ (mul_pos bp (mul_pos bp zp)) sp]
  linarith only [mul_le_mul_of_nonneg_right q bp.le]

theorem guard_sound (zp : 0 < (Z:ℝ)) (sp : 0 < (S:ℝ)) (pp : 0 < (P:ℝ))
    (tp : 0 < (T:ℝ)) (h : guard n Z S P T t i z u v = true) :
    direction (n+1) (t/T) (i/P) 1 (u/S) (v/S) := by
  unfold guard at h
  have bp : 0 < ((T*P*S:ℤ):ℝ) := by push_cast;positivity
  apply root zp sp bp _ h
  have l := (Int.cast_le (R:=ℝ)).mpr (min_le_right (T*P*S) (t*P*S-i*u*T))
  apply (div_le_div_of_nonneg_right l bp.le).trans
  push_cast
  field_simp
  exact le_of_eq (by ring)

theorem price_sound (zp : 0 < (Z:ℝ)) (sp : 0 < (S:ℝ)) (ep : 0 < (E:ℝ))
    (mp : 0 ≤ (μ:ℝ)) (h : charge j Z S E K μ A R z = true) :
    Fund j K (μ/S) (A/E) (R/E) := by
  rw [charge,decide_eq_true_eq] at h
  obtain ⟨u,v,w⟩ := h
  have a : 0 ≤ (z:ℝ) := by exact_mod_cast u
  refine Fund.at_tangent ((z:ℝ)/Z) (div_nonneg a zp.le) (div_nonneg mp sp.le) ?_ ?_
  · have q := (Int.cast_le (R:=ℝ)).mpr v
    push_cast at q
    rw [div_pow]
    field_simp
    rw [div_le_div_iff₀ ep (mul_pos sp (pow_pos zp _))]
    linarith only [q]
  have q := (Int.cast_le (R:=ℝ)).mpr w
  push_cast at q
  rw [div_pow]
  field_simp
  rw [div_le_div_iff₀ (mul_pos sp (pow_pos zp _)) ep]
  linarith only [q]

#print axioms guard_sound
#print axioms price_sound
end Prophet58.Encounter.Wait.Integer
