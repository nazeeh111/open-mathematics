import Comparison.Increment

/-!
A linear upper bound for the signed cost, without solving for the
feedback state. The variable q is the ratio of the two crossing
masses when that ratio is at most one. It is not a take probability.
-/
namespace Prophet58.Encounter
open Set
noncomputable section
set_option maxHeartbeats 2600000

variable {s u v A B x y z p : ℝ} {m b : ℕ}

def guard (m b : ℕ) (s u v : ℝ) :=
  ((b:ℝ)+1-((m:ℝ)+2))*s ≤ u ∧
    ∀ q ∈ Icc (0:ℝ) 1, s*(1-((b:ℝ)+1)*(1-q)-q^(m+2)) ≤ q*u-v

theorem linear_majorant (h : guard m b s u v) (a : 0 ≤ A) (e : 0 ≤ B) :
    ∃ q ∈ Icc (0:ℝ) 1,
      s*(((b:ℝ)+1-takeMass m q)*A+(passMass m q-b)*B) ≤ u*A-v*B := by
  rcases le_total B A with t|t
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    have l := h.2 1 ⟨zero_le_one,le_rfl⟩
    simp only [takeMass,passMass,one_pow,mul_one]
    simp only [sub_self,mul_zero,sub_zero,one_pow,mul_one,one_mul] at l
    linarith only [mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr t),
      mul_le_mul_of_nonneg_right l e]
  have t' : 0 < B ∨ B = A := by
    rcases e.eq_or_lt with u|u
    · right; linarith
    · exact Or.inl u
  rcases t' with g|g
  · let q := A/B
    have d : q ∈ Icc (0:ℝ) 1 := ⟨div_nonneg a e,(div_le_one g).mpr t⟩
    refine ⟨q,d,?_⟩
    have eq : A=q*B := (div_mul_cancel₀ A g.ne').symm
    have l := mul_le_mul_of_nonneg_right (h.2 q d) e
    rw [eq]
    simp only [takeMass,passMass,pow_succ q (m+1)] at l ⊢
    linarith only [l]
  refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
  have l := mul_le_mul_of_nonneg_right (h.2 1 ⟨zero_le_one,le_rfl⟩) e
  simp only [takeMass,passMass,one_pow,mul_one,sub_self,mul_zero,sub_zero,one_mul] at l ⊢
  rw [g] at l ⊢
  linarith only [l]

theorem majorant (h : guard m b s u v)
    (pl : 0 ≤ p) (pu : p ≤ 1) (l : x ≤ y) (r : y ≤ z) :
    ∃ q ∈ Icc (0:ℝ) 1, s * localCost m b p x y z q ≤
      p*u*(y-x)+(1-p)*v*(y-z) := by
  obtain ⟨q,qh,H⟩ := linear_majorant h (mul_nonneg pl (sub_nonneg.mpr l))
    (mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr r))
  exact ⟨q,qh,by unfold localCost; linarith only [H]⟩

/-- Necessity of the same tests if both nonnegative crossing masses
may be chosen freely. -/
theorem required (hs : 0 ≤ s)
    (h : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∃ q ∈ Icc (0:ℝ) 1,
      s*(((b:ℝ)+1-takeMass m q)*A+(passMass m q-b)*B) ≤ u*A-v*B) :
    guard m b s u v := by
  constructor
  · obtain ⟨q,qh,H⟩ := h 1 0 zero_le_one le_rfl
    have w := mul_le_mul_of_nonneg_left (take_range m qh).2 hs
    linarith only [w,H]
  intro x hx
  obtain ⟨q,qh,H⟩ := h x 1 hx.1 zero_le_one
  have t := tangent (m+1) hx.1 qh.1
  rw [Nat.cast_succ] at t
  unfold takeMass passMass at H
  linarith only [H,mul_le_mul_of_nonneg_left t hs]

#print axioms majorant
#print axioms required
end
end Prophet58.Encounter
