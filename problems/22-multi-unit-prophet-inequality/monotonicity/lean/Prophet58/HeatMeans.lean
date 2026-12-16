import Prophet58.Calibrated

/-! Exact first three moments of the two spatial displacements,
and bounds for the three terms in the fourth-order remainder. -/
namespace Prophet58.Heat
noncomputable section

def ds (p u : ℝ) := -(1-p)*u
def dr (p u : ℝ) := p*u
def ls (p g a u : ℝ) := a*u^2*((1-p)*g)
def lr (p g a u : ℝ) := a*u^2*(1-p*g)

variable {p g a u : ℝ}

theorem levels (hp : 0 ≤ p) (hq : p ≤ 1) (hg : 0 ≤ g) (hi : g ≤ 1)
    (ha : 0 ≤ a) (u : ℝ) :
    (0 ≤ ls p g a u ∧ ls p g a u ≤ a*u^2) ∧
    (0 ≤ lr p g a u ∧ lr p g a u ≤ a*u^2) := by
  have k := mul_nonneg ha (sq_nonneg u)
  exact ⟨⟨mul_nonneg k (mul_nonneg (sub_nonneg.mpr hq) hg),
    mul_le_of_le_one_right k (mul_le_one₀ (by linarith) hg hi)⟩,
    ⟨mul_nonneg k (sub_nonneg.mpr (mul_le_one₀ hq hg hi)),
      mul_le_of_le_one_right k (sub_le_self _ (mul_nonneg hp hg))⟩⟩

theorem average (p g a u : ℝ) :
    mix p (ls p g a u) (lr p g a u) = (1-p)*u^2*a := by
  unfold mix ls lr
  ring

theorem second (p u : ℝ) : mix p ((ds p u)^2) ((dr p u)^2) = p*(1-p)*u^2 := by
  unfold mix ds dr
  ring

def main (P A B d l : ℝ) := d*P+(d^2-l)/2*A+(d^3-3*l*d)/6*B
def error (d l : ℝ) := d^4/24+l*d^2/4+5*l^2/32

theorem cubic (p g a u P A B : ℝ) :
    mix p (main P A B (ds p u) (ls p g a u)) (main P A B (dr p u) (lr p g a u)) =
      (1-p)*u^2*((p-a)*A/2 + p*u*(2*p-1-3*a*(1-g))*B/6) := by
  unfold mix main ds dr ls lr
  ring

private theorem approx {d l : ℝ}
    (h : d^2 ≤ u^2) (hl : 0 ≤ l) (hu : l ≤ a*u^2) :
    error d l ≤ (1/24+a/4)*u^2*d^2 + 5/32*a*u^2*l := by
  unfold error
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg d),
    mul_le_mul_of_nonneg_right hu (sq_nonneg d),mul_le_mul_of_nonneg_right hu hl]

theorem fourth (hp : 0 ≤ p) (hq : p ≤ 1) (hg : 0 ≤ g) (hi : g ≤ 1)
    (ha : 0 ≤ a) (u : ℝ) :
    mix p (error (ds p u) (ls p g a u)) (error (dr p u) (lr p g a u)) ≤
      (1-p)*u^4*(p*(1/24+a/4)+5*a^2/32) := by
  obtain ⟨s,t⟩ := levels hp hq hg hi ha u
  have bound (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : (x*u)^2 ≤ u^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hx hh)
  have v : (ds p u)^2 ≤ u^2 := by
    rw [ds,neg_mul,neg_sq]
    exact bound _ (sub_nonneg.mpr hq) (by linarith only [hp])
  have m := mix_mono hp hq (approx (a := a) v s.1 s.2) (approx (a := a) (bound _ hp hq) t.1 t.2)
  refine m.trans_eq ?_
  have w := average p g a u
  have e := second p u
  unfold dr at e
  unfold mix at w e ⊢
  linarith only [congrArg (fun x : ℝ => (1/24+a/4)*u^2*x) e,
    congrArg (fun x : ℝ => 5/32*a*u^2*x) w]

end
end Prophet58.Heat
