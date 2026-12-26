import Direct.SliceCharts

/-! A weighted interpolation theorem for sparse signed subcube expansions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X R I : Type} [DecidableEq X] [Fintype X] [Ring R]
    {H Z : I → Finset X} {J : Finset I} {d l a M : ℕ}
    {w : I → R} {p : X → ℕ} {A B : Finset (Finset X)}

/-- A itself need not be downward closed. Each point has a short lower
witness throughout whose interval the displayed sum stays nonzero.
B lists the forbidden positive terms. The price of a covering point
is the ninth power of the product on its missing coordinates. -/
theorem interpolate (size : d = 4*(a+1)) (quota : 4*J.card ≤ 2^l)
    (on : ∀ x, 1 ≤ p x) (pos : 1 ≤ M)
    (lim : ∀ j ∈ J, (∏ x ∈ H j ∪ Z j, p x) ≤ M)
    (low : ∀ x ∈ A, ∃ P ⊆ x, P.card ≤ a ∧
      ∀ y, P ⊆ y → y ⊆ x → expansion J H Z w y ≠ 0)
    (high : ∀ P ∈ B, P.card ≤ a ∧ ∀ y, P ⊆ y → expansion J H Z w y = 0) :
    ∃ D : Finset (Finset X),
      (∀ x ∈ A, ∃ Y ∈ D, x ⊆ Y) ∧
      (∀ Y ∈ D, ∀ P ∈ B, ¬P ⊆ Y) ∧
      D.card ≤ (J.card * 2^(d*l)+1)^d ∧
      (∑ Y ∈ D, (∏ x ∈ Yᶜ, p x)^9) ≤ (J.card * 2^(d*l)+1)^d * (M^d)^9 := by
  obtain ⟨r,g⟩ := average (H := H) quota (show 0 < d by omega)
  let D := listing (chart r J H Z w l) a
  have cap : D.card ≤ (J.card * 2^(d*l)+1)^d :=
    bounded_listing (fun j => small_chart j)
  refine ⟨D, ?_, ?_, cap, ?_⟩
  · intro x hx
    obtain ⟨P,e,h,wit⟩ := low x hx
    exact hits_chart size g h e wit
  · intro Y h P e
    obtain ⟨s,k⟩ := high P e
    refine listed_safe h s (fun j y hy z => ?_)
    have val := in_chart hy
    simp only [peakList, mem_filter] at val
    exact val.2.1 (k _ z)
  · refine (sum_le_sum (g := fun _ => (M^d)^9)
      (fun _ h => Nat.pow_le_pow_left (charge_chart on pos lim h) 9)).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ cap

end Direct.Slice
