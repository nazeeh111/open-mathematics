import Direct.PolyBias
import Direct.PolyCover
import Direct.PolyLift
import Direct.PolyMarkov
import Direct.PolyWaveSelector
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
## Fractional certificates for a drop in value

Take an arbitrary finite sample of words on which the polynomial drops by at
least `b`. Its largest coordinate load controls the degree of a lifted selector
polynomial. The derivative at zero bias then bounds the sample size in terms
of this load. A finite covering argument converts the estimate into weights.
-/

open Finset

namespace Direct.PolySign

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A nonempty sample, allowing repetitions, has a frequently changed bit. -/
theorem gap_packing {D : ℕ} (hD : 1 ≤ D) {p : (I → Bool) → ℝ}
    (hp : Direct.PolyFlip.DegreeLE D p) (x : I → Bool) {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (h : ∀ z, |p z| ≤ L) {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (y : J → I → Bool) (hy : ∀ j, b ≤ p x - p (y j)) :
    ∃ i, (Fintype.card J : ℝ) ≤ 96 * (D : ℝ)^2 * L / b *
      ↑(univ.filter (fun j => y j i ≠ x i)).card := by
  let G (j : J) := univ.filter fun i => y j i ≠ x i
  let load (i : I) := (univ.filter fun j => i ∈ G j).card
  -- One positive drop supplies a changed bit, even without assuming I nonempty.
  obtain ⟨j⟩ := ‹Nonempty J›
  have ne : y j ≠ x := by
    intro e
    have bad := hy j
    rw [e, sub_self] at bad
    exact not_le_of_gt hb bad
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ne
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset I) load ⟨i₀, mem_univ _⟩
  have pos : 1 ≤ load i := by
    apply le_trans _ (hi i₀ (mem_univ _))
    exact card_pos.mpr ⟨j, by simp [G, hi₀]⟩
  obtain ⟨m, q, hm, hm2, hd, ho, ht, hr⟩ := selector_exists (load i) pos
  obtain ⟨u, hu, huL, hu0, hu1⟩ := selector_lift hp x G (fun k => hi k (mem_univ _))
    h q hd ho ht hr
  obtain ⟨f, hf, hfL, hc⟩ := bias_polynomial hu huL
  have flip (k : J) : (fun a => if a ∈ G k then !(x a) else x a) = y k := by
    funext a
    simp only [G, mem_filter, mem_univ, true_and]
    cases x a <;> cases y k a <;> rfl
  have drop : (Fintype.card J : ℝ) * b ≤ -f.coeff 1 := by
    rw [hc, ← sum_neg_distrib]
    calc
      _ = ∑ _k : J, b := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro k _
        rw [hu0, hu1, flip, neg_sub]
        exact hy k
  have hdeg : 1 ≤ m * D := Nat.mul_pos hm hD
  have square : (m : ℝ)^2 ≤ 12 * (load i : ℝ) := by exact_mod_cast hm2
  refine ⟨i, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  calc
    _ ≤ 8 * ((m * D : ℕ) : ℝ)^2 * L := drop.trans (endpoint_bound hdeg f hf hL.le hfL)
    _ = (m : ℝ)^2 * (8 * (D : ℝ)^2 * L) := by rw [Nat.cast_mul]; ring
    _ ≤ 12 * (load i : ℝ) * (8 * (D : ℝ)^2 * L) :=
      mul_le_mul_of_nonneg_right square
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hL.le)
    _ = _ := by simp only [load, G, mem_filter, mem_univ, true_and]; ring

/-- Every word with a drop of at least `b` changes positions of total weight
at least one. The total cost is independent of the number of coordinates. -/
theorem gap_cover {D : ℕ} (hD : 1 ≤ D) {p : (I → Bool) → ℝ}
    (hp : Direct.PolyFlip.DegreeLE D p) (x : I → Bool) {L b : ℝ} (hL : 0 < L)
    (hb : 0 < b) (h : ∀ z, |p z| ≤ L) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 96 * (D : ℝ)^2 * L / b ∧
      ∀ z, b ≤ p x - p z → 1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i := by
  classical
  let R := {z : I → Bool // b ≤ p x - p z}
  let A (r : R) := univ.filter fun i => r.val i ≠ x i
  have hC : 0 ≤ 96 * (D : ℝ)^2 * L / b :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hL.le) hb.le
  obtain ⟨w, hw, cost, cover⟩ := finite_cover_exact hC A (by
    intro J _ _ _ g
    simp only [A, mem_filter, mem_univ, true_and]
    exact gap_packing hD hp x hL hb h (fun j => (g j).val) (fun j => (g j).property))
  exact ⟨w, hw, cost, fun z hz => cover ⟨z, hz⟩⟩

end Direct.PolySign
