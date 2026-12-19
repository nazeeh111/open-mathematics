import Weights

/-!
# Symmetric translation tests

For a real function, a vanishing linear combination of translations
also vanishes after reversing every translation. This permits the use
of either of two opposite displacements of a private point.
-/

namespace AJT.Weights.Frame
open Finset
noncomputable section

variable {K I A D X : Type} [Field K] [Fintype K] [Fintype A]

lemma reverse_shifts (C : K → ℝ) (x : A → K) (g : A → ℝ)
    (zero : ∀ t, ∑ a, g a * C (x a + t) = 0) (t : K) :
    ∑ a, g a * C (-x a + t) = 0 := by
  let P (y : A → K) (u : K) := ∑ a, g a * C (y a + u)
  let Z (y : A → K) (a b : A) (u : K) :=
    g a * C (y a + u) * (g b * C (y b + u))
  have expand (y : A → K) :
      ∑ u, P y u ^ 2 = ∑ a, ∑ b, ∑ u, Z y a b u := by
    simp only [P,pow_two,sum_mul_sum]
    rw [sum_comm]
    apply Fintype.sum_congr
    intro a
    rw [sum_comm]
  have pair (a b : A) : (∑ u, Z (-x) a b u) = ∑ u, Z x a b u := by
    rw [← Equiv.sum_comp (Equiv.addLeft (x a + x b)) (Z (-x) a b)]
    apply Fintype.sum_congr
    intro u
    simp only [Z,Pi.neg_apply,Equiv.coe_addLeft]
    rw [show -x a + (x a+x b+u) = x b+u by ring,
      show -x b + (x a+x b+u) = x a+u by ring]
    ring
  have sq : ∑ u, P (-x) u ^ 2 = 0 := by
    rw [expand]
    simp_rw [pair]
    rw [← expand]
    simp [P,zero]
  have q := (sum_eq_zero_iff_of_nonneg (fun (u : K) (_ : u ∈ univ) => sq_nonneg (P (-x) u))).mp sq t (mem_univ _)
  exact sq_eq_zero_iff.mp q

variable [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [AddCommGroup X] [Module K X] [Fintype X]

def Hit (L : I → X →ₗ[K] K) (R : X →ₗ[K] K) : Prop :=
  ∃ μ : I → K, ∀ x, R x ≠ 0 → ∃ i, μ i ≠ 0 ∧ (L i x = μ i ∨ L i x = -μ i)

variable (B : Frame K A D)

lemma test_shift [Nonempty A] (L : I → X →ₗ[K] K)
    (R : X →ₗ[K] K) (hit : Hit L R)
    (v : (I → D) → ℝ) (w : X →ₗ[K] K) (c : K) :
    B.detects L v (w + c • R) ↔ B.detects L v w := by
  classical
  obtain ⟨μ,hμ⟩ := hit
  have ex (i : I) : ∃ u : A → ℝ, ∃ r : A → D → ℝ,
      (∀ a, 0 < u a) ∧ Same B.letter B.u r ∧
      (μ i ≠ 0 → ∀ d e t, ∑ a, u a * r a d * r a e *
        B.C (B.letter a * μ i + t) = 0) := by
    by_cases hi : μ i = 0
    · exact ⟨fun _ => 1, B.u, fun _ => zero_lt_one, fun _ _ => Iff.rfl, fun n => (n hi).elim⟩
    obtain ⟨u,r,hu,hk,hs⟩ := B.cancel (μ i) hi
    exact ⟨u,r,hu,hk,fun _ => hs⟩
  choose g u hg hs hc using ex
  rw [B.seen_iff L v _ u hs,B.seen_iff L v w u hs,
    B.detects_iff L g u hg,B.detects_iff L g u hg]
  have eq (x : X) : B.test L g u v (w+c • R) x = B.test L g u v w x := by
    by_cases h0 : R x = 0
    · simp [test,h0]
    obtain ⟨i,ne,hi⟩ := hμ x h0
    have hz (t : X →ₗ[K] K) : B.test L g u v t x = 0 := by
      apply B.test_zero L g u v t x i
      intro d e a
      rcases hi with h|h
      · rw [h]
        exact hc i ne d e a
      simp_rw [h,mul_neg]
      exact reverse_shifts B.C (fun r => B.letter r * μ i)
        (fun r => g i r * u i r d * u i r e) (hc i ne d e) a
    rw [hz,hz]
  rw [Fintype.sum_congr _ _ eq]

#print axioms test_shift
end
end AJT.Weights.Frame
