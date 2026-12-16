import Block
import Potential

/-!
# Discrepancy of a multiplicatively dilated interval

This bound is one-sided. The fixed sum of distances will supply the
opposite side when the imbalance is evaluated.
-/

namespace Balance.Interval
open Finset
variable {n c B q : ℕ}

lemma decompose (n c b B q : ℕ) :
    #(hits n c b B) ≤ #(hits n c b (B-q)) + #(lastHits n c b B q) := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  simp only [hits, lastHits, mem_filter, mem_union, mem_Icc, mem_Ioc] at hx ⊢
  omega

/-- Each block charges one unit to the potential. -/
theorem discrepancy (hp : (n+1).Prime) (hc : 1 ≤ c) (hc' : c ≤ n)
    (b : ℕ) (hB : B ≤ n) :
    (n+1) * #(hits n c b B) ≤ b*B + (n+1) * potential n c B := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases he : B = 0
    · subst B
      have hh : hits n c b 0 = ∅ := by
        ext x
        simp [hits]
      simp [hh]
    obtain ⟨q,h⟩ := choose_closest hp hc hc' (by omega) hB
    have hq := h.pos
    have hq' := h.le
    have prev := ih (B-q) (by omega) (by omega)
    have rest := Nat.mul_le_mul_left (n+1) (h.last_card b)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n+1) (_ / _)] at rest
    have hh := Nat.div_mul_le_self (q*b) (n+1)
    have hphi := Nat.mul_le_mul_left (n+1)
      (show potential n c (B-q)+1 ≤ potential n c B from h.decrease hB)
    rw [Nat.mul_add, Nat.mul_one] at hphi
    have htot := Nat.mul_le_mul_left (n+1) (decompose n c b B q)
    rw [Nat.mul_add] at htot
    have hbase : b*(B-q) + q*b = b*B := by
      rw [Nat.mul_comm q b, ← Nat.mul_add, Nat.sub_add_cancel hq']
    omega

end Balance.Interval
