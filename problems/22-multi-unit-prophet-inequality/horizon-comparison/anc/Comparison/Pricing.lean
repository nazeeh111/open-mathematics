import Comparison.Matrix

/-!
For every cell of a packed row, check the intercept, the final slope,
and the value at each knot of a certified price polygon. Both packed
forms use the same positive denominator. The polygon itself is checked
separately so its proof can be shared by many rows.
-/
namespace Prophet58.Support
open Channel Channel.Form

/-- The forms store the scaled intercept and slope in that order. -/
def fits (n den : ℕ) (a b : Form) (ps : Prices) : Bool :=
  nonneg n (-a) &&
  le n (times P b) (lit n (den*largest)) &&
  Batch.checks n den a b ps

theorem fits_sound {n den d μ i : ℕ} {a b : Form} {A B : ℕ → ℝ}
    {ps : List (ℕ × ℕ × ℕ)} {l : ℝ}
    (hd : 0 < den)
    (ha : Realizes n a (fun i => (den:ℝ)*A i))
    (hb : Realizes n b (fun i => (den:ℝ)*B i))
    (hs : slopeTest d μ ps = true)
    (h : fits n den a b (lines ps) = true) (hi : i < n) (hl : 0 ≤ l) :
    A i + l * B i ≤ weight μ * l^(d+1) := by
  simp only [fits,Bool.and_eq_true] at h
  have pos : 0 < (den:ℝ) := Nat.cast_pos.mpr hd
  have intercept : 0 ≤ -A i := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_zero,mul_neg]
    exact ha.neg.check h.1.1 hi
  have cert : Accept (B i) (-A i) (lines ps) := by
    constructor
    · have e := (hb.scale P).compare (lit_ok n (den*largest)) h.1.2 hi
      rw [Nat.cast_mul] at e
      rw [rateOf,le_div_iff₀ P_pos,mul_comm]
      exact le_of_mul_le_mul_left (by rw [mul_left_comm]; exact e) pos
    intro p c hc
    have e := Batch.sound ha hb h.2 hc hi
    rw [Line,rateOf,rateOf,le_div_iff₀ P_pos,sub_neg_eq_add,add_mul,
      mul_right_comm _ (B i),div_mul_cancel₀ _ P_pos.ne',mul_comm (A i)]
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add,mul_left_comm _ (p:ℝ),mul_left_comm _ (P:ℝ)]
    exact e
  linarith only [prices_sound hs cert intercept hl]

end Prophet58.Support


