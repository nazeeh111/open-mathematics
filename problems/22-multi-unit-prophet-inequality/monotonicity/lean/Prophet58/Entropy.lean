import Prophet58.Tree
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
A proof of the stopped log-moment inequality on a binary tree using
only the tangent inequality for the exponential. No external
information-theoretic inequality is assumed.
-/

namespace Prophet58
noncomputable section
open Real

def phi (a p : ℝ) : ℝ :=
  p * (log p - log a) + (1-p) * (log (1-p) - log (1-a))

theorem atom {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (v : ℝ) :
    x - a * exp (-v) ≤ x * (log x - log a + v) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simpa using (mul_nonneg ha.le (exp_pos (-v)).le)
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (log a + -v - log x)) hx.le
  rw [exp_sub, exp_add, exp_log hx, exp_log ha,
    mul_div_cancel₀ _ hx.ne'] at h
  linarith only [h]

theorem mixture_positive {a u v : ℝ} (ha : 0 < a) (hb : a < 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < mix a u v :=
  add_pos (mul_pos ha hu) (mul_pos (sub_pos.mpr hb) hv)

theorem log_sum {p a u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < a) (hb : a < 1) (hu : 0 < u) (hv : 0 < v) :
    -log (mix a u v) ≤ phi a p + mix p (-log u) (-log v) := by
  have h := mixture_positive ha hb hu hv
  have x := atom hp ha (log (mix a u v) - log u)
  have y := atom (sub_nonneg.mpr hp') (sub_pos.mpr hb) (log (mix a u v) - log v)
  rw [neg_sub, exp_sub, exp_log hu, exp_log h, ← mul_div_assoc] at x
  rw [neg_sub, exp_sub, exp_log hv, exp_log h, ← mul_div_assoc] at y
  have ht : a*u/mix a u v + (1-a)*v/mix a u v = 1 := by
    rw [← add_div]
    exact div_self h.ne'
  unfold phi
  rw [show mix p (-log u) (-log v) = p*(-log u)+(1-p)*(-log v) from rfl]
  linarith only [x,y,ht]

theorem support {a p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < a) (hb : a < 1) (u : ℝ) :
    -log (a + (1-a)*exp (-u)) - u*(1-p) ≤ phi a p := by
  have h := log_sum hp hp' ha hb zero_lt_one (exp_pos (-u))
  simp only [mix, mul_one, log_one, log_exp] at h
  linarith only [h]

def unused : Tree → ℝ
  | .full l => l
  | .forced .. => 0
  | .step p _ _ s r => mix p (unused s) (unused r)

def forced : Tree → ℝ
  | .full _ => 0
  | .forced j _ => j
  | .step p _ _ s r => mix p (forced s) (forced r)

/-- Exponential moment for the stopped, constant-probability reference tree. -/
def reference (a s d : ℝ) : Tree → ℝ
  | .full l => exp (-(a*s)*l)
  | .forced j _ => exp (-d*j)
  | .step _ _ _ l r => mix a (reference a s d l) (reference a s d r)

theorem reference_pos {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (s d : ℝ) (t : Tree) : 0 < reference a s d t := by
  induction t with
  | full | forced => exact exp_pos _
  | step _ _ _ _ _ l r => exact mixture_positive ha hb l r

theorem stopped {M cap y a : ℝ} {b : ℕ} {t : Tree} {f : ℝ → ℝ}
    (h : Valid M cap f b y t) (ha : 0 < a) (hb : a < 1) (s d : ℝ) :
    -log (reference a s d t) ≤ sumFee (phi a) t + a*s*unused t + d*forced t := by
  induction h with
  | full =>
    simp only [reference,log_exp,sumFee,unused,forced]
    exact le_of_eq (by ring)
  | forced =>
    simp only [reference,log_exp,sumFee,unused,forced]
    exact le_of_eq (by ring)
  | @step b y p w l r _ _ hp _ hp1 _ _ _ _ ih1 ih2 =>
    have e := log_sum hp.le hp1.le ha hb (reference_pos ha hb s d l)
      (reference_pos ha hb s d r)
    have he := add_le_add le_rfl (mix_mono hp.le hp1.le ih1 ih2)
      (a := phi a p)
    simp only [reference,sumFee,unused,forced]
    refine (e.trans he).trans ?_
    unfold mix
    exact le_of_eq (by ring)

/-- Scalar elimination of the two boundary lengths. The hypotheses record,
respectively, the unused-slot and label estimates in the tree model. -/
theorem boundary_elimination {M cap y a H k s d u : ℝ}
    {b : ℕ} {t : Tree} {f : ℝ → ℝ}
    (h : Valid M cap f b y t) (ha : 0 < a) (hb : a < 1)
    (hu : a*unused t = deficit t)
    (hl : sumFee (phi a) t + d*forced t ≤
      H - (H/k)*deficit t + u*deficit t) :
    -log (reference a s d t) - H ≤ (s+u-H/k)*deficit t := by
  have hst := stopped h ha hb s d
  have hs := congrArg (fun v => s*v) hu
  dsimp at hs
  linarith only [hs,hst,hl]

end
end Prophet58
