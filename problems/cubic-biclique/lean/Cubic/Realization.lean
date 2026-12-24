import Cubic.Core
import Cubic.Local
import Cubic.LocalRule
import Cubic.Lower
import Cubic.LowerPair

/-! Substitute the biclique powers into the induction inequalities. -/
noncomputable section
namespace Cubic
open Finset
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ}

namespace Realization

/-- The share from a neighbour of old degree d. Its value at d ≤ 1 is
irrelevant, since no edge remains incident to such a neighbour. -/
noncomputable def share (W : Matrix S S ℝ) : Price S :=
  fun m n r d => cost W m n r d ^ (1 / ((d - 1 : ℕ) : ℝ))

omit [DecidableEq S] in
theorem share_power (h : Normal W μ) {m n : S → ℝ} {r d : ℕ}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hd : 2 ≤ d) :
    share W m n r d ^ (d-1) = cost W m n r d := by
  rw [share, one_div]
  exact Real.rpow_inv_natCast_pow (cost_nonneg h.nonneg hm hn r d) (by omega)

omit [DecidableEq S] in
theorem leaf_bound (h : Normal W μ) {m n : S → ℝ} {r : ℕ}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hr : 0 < r) :
    (∑ x, m x * (∑ y, tilt W n x y) ^ r) ≤ cost W m n r 1 ^ r := by
  unfold cost
  rw [Nat.cast_one, mul_one, one_div, Real.rpow_inv_natCast_pow
    (bic_nonneg h.nonneg hm hn 1 r) hr.ne', bic_one_left]
  exact le_rfl

theorem prices (h : Normal W μ) : Prices (cost W) μ := by
  refine ⟨fun hm hn => cost_nonneg h.nonneg hm hn, cost_swap h.symm, ?_⟩
  unfold cost
  exact Real.one_le_rpow (one_le_K h) (by positivity)

omit [DecidableEq S] in
theorem ninth (h : Normal W μ) : cost W μ μ 3 3 ^ 9 = K W μ := by
  have hk : 0 ≤ K W μ := bic_nonneg h.nonneg h.mass h.mass 3 3
  unfold cost
  rw [show (1 : ℝ) / (↑(3 : ℕ) * ↑(3 : ℕ)) = (↑(9 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow hk (by decide : (9 : ℕ) ≠ 0)

theorem single (h : Normal W μ) {b : ℝ} (hr : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ b) :
    SingleBounds (cost W) (share W) W μ (eta (K W μ) b) := by
  refine ⟨(eta_pos (zero_lt_one.trans_le (one_le_K h)) b).le, fun hm hn r d => Real.rpow_nonneg (cost_nonneg h.nonneg hm hn r d) _,
    fun hm hn hd => share_power h hm hn hd,
    fun hm hn hr => leaf_bound h hm hn hr,
    fun hm hn hl hd he her => local_bound h.nonneg hm hn hl hd he her, ?_⟩
  have sq : share W μ μ 3 3 * share W μ μ 3 3 = cost W μ μ 3 3 := by
    rw [← pow_two]
    exact share_power h h.mass h.mass (r := 3) (d := 3) (by decide)
  rw [sq]
  exact wheel_cost_bound h hr

end Realization

/-- The variable-measure bound with a discount at every triangle. -/
theorem admissible_bound (h : Normal W μ) {b : ℝ} (hb : 2 / 9 ≤ b)
    (hr : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ b)
    {m : V → S → ℝ} (hv : Valid E m μ) :
    part E W m ≤ eta (K W μ) b ^ E.triangles.card * bound (cost W) E m := by
  have two : TwoBound (cost W) W μ (eta (K W μ) b) := pair_bound h hr
  have hf : 1 ≤ eta (K W μ) b ^ 4 * cost W μ μ 3 3 ^ 6 := by
    rw [show cost W μ μ 3 3 = K W μ ^ (1 / 9 : ℝ) by norm_num [cost,K]]
    exact four_price (one_le_K h) hb
  have hp := Realization.prices h
  have hs := Realization.single h hr
  apply induction_bound h hp hs product_rule _ hf hv
  exact fun hv hp' => two_step h hv hp hp' hs.discount two

/-- Theorem 4.3 with the explicit constant in equation (3.5). -/
theorem paper_admissible (h : Normal W μ) {m : V → S → ℝ} (hv : Valid E m μ) :
    part E W m ≤ paperEta W μ ^ E.triangles.card * bound (cost W) E m := by
  obtain ⟨b,hb,hw,he⟩ := paper_exponent h
  rw [← he]
  exact admissible_bound h hb hw hv

/-- A wheel bound at exponent b gives the same discount on every
cubic graph. No choice of graph enters the value of eta. -/
theorem regular_discount (h : Normal W μ) {b : ℝ} (hb : 2 / 9 ≤ b)
    (hr : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ b)
    (he : E.Simple) (h3 : E.CubicGraph) :
    (part E W (fun _ => μ)) ^ 6 ≤
      (eta (K W μ) b ^ E.triangles.card) ^ 6 * (K W μ) ^ Fintype.card V := by
  have hv : Valid E (fun _ => μ) μ :=
    ⟨he, fun v => (h3 v).le, fun _ => h.mass, fun v _ => ⟨h3 v, rfl⟩⟩
  exact cubic_of_bound h he h3 (Realization.ninth h) (admissible_bound h hb hr hv)

/-- The normalized inequality, with no analytic hypotheses other than
the row and positivity conditions recorded in Normal. -/
theorem regular_bound (h : Normal W μ) (he : E.Simple) (h3 : E.CubicGraph) :
    (part E W (fun _ => μ)) ^ 6 ≤ (K W μ) ^ Fintype.card V := by
  simpa only [eta_endpoint, one_pow, one_mul] using
    regular_discount h (by norm_num : (2 : ℝ) / 9 ≤ 8 / 9) (wheel_of_upper h (wheel_upper h)) he h3

/-- Restoring the counting measure without the triangle improvement. -/
theorem transport_plain {H : Matrix S S ℝ} {a : S → ℝ} {c : ℝ}
    (he : E.Simple) (h3 : E.CubicGraph) (hc : 0 < c)
    (hs : ∀ i j, H i j = c * a i * a j * W i j) (h : Normal W (fun i => a i ^ 3)) :
    Z E H ^ 6 ≤ Z K33 H ^ Fintype.card V := by
  rw [Z_K33]
  simpa only [one_pow,one_mul] using
    transport (η := 1) he h3 hc hs (by simpa only [one_pow,one_mul] using regular_bound h he h3)

/-- Sufficient diagonal representation. The matrix U need not be invertible. -/
theorem of_congruence {H U : Matrix S S ℝ} {d : S → ℝ} {k : S}
    (hs : H.transpose = H) (hn : ∀ i j, 0 ≤ H i j) (h : ∃ i j, 0 < H i j)
    (hu : H = U * Matrix.diagonal d * U.transpose) (hk : ∀ i, i ≠ k → d i ≤ 0)
    (he : E.Simple) (h3 : E.CubicGraph) :
    Z E H ^ 6 ≤ Z K33 H ^ Fintype.card V := by
  obtain ⟨_,_,_,hc,_,hm,hf⟩ := Normalization.of_diagonalization hs hn h hu hk
  exact transport_plain he h3 hc hf hm

end Cubic
