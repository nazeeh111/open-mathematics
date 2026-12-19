import Generic.Neighbour

/-!
# A translation test with a signed auxiliary offset

A letter consists of a field element and an offset. Only the first
component enters the sum of normals or the tested tensor. Positivity
is needed after summing over all offsets at a fixed word.
-/
namespace AJT.Weights.Path.Sector
open Finset
noncomputable section
variable {K I A D X : Type} [Field K] [Fintype K]
    [Fintype I] [Fintype A] [Nonempty A]
    [AddCommGroup X] [Module K X] [Fintype X]

omit [Fintype K] in
private lemma kill_factor [DecidableEq I] (C : K → ℝ) (g : I → A → ℝ)
    (l : I → A → K) (i : I)
    (h : ∀ z, ∑ a, g i a * C (l i a + z) = 0) (t : K) :
    (∑ x : I → A, (∏ j, g j (x j)) * C ((∑ j, l j (x j)) + t)) = 0 := by
  apply sum_zero_by_update i
  intro x
  let L := ∑ j ∈ univ.erase i, l j (x j)
  let G := ∏ j ∈ univ.erase i, g j (x j)
  have hz := congrArg (fun u : ℝ => G * u) (h (L + t))
  dsimp only at hz
  rw [mul_zero, mul_sum] at hz
  rw [← hz]
  apply Fintype.sum_congr
  intro a
  have hl : (∑ j, l j (Function.update x i a j)) = l i a + L := by
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hg : (∏ j, g j (Function.update x i a j)) = G * g i a := by
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hl, hg, add_assoc, mul_assoc]

lemma translated_zero (C : K → ℝ) (mean : ∑ a, C a = 0)
    (d : K) (L : X →ₗ[K] K) (hL : L ≠ 0) :
    (∑ x, C (L x + d)) = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, L y ≠ 0 := by
    by_contra! hn
    exact hL (LinearMap.ext hn)
  let z := (L y)⁻¹ • y
  have hz : L z = 1 := by simp [z,hy]
  have hc (x : X) : ∑ t : K, C (L (x + t • z) + d) = 0 := by
    simp only [map_add, map_smul, hz, smul_eq_mul, mul_one]
    simp_rw [add_right_comm (L x) _ d]
    exact (Equiv.sum_comp (Equiv.addLeft (L x + d)) C).trans mean
  have hh : (∑ t : K, ∑ x, C (L (x + t • z) + d)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero (fun x _ => hc x)
  have hfix (t : K) : ∑ x, C (L (x + t • z) + d) = ∑ x, C (L x + d) :=
    Equiv.sum_comp (Equiv.addRight (t • z)) (fun x => C (L x + d))
  simp only [hfix, sum_const, card_univ, nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

variable [Fintype D] [DecidableEq I]

def total (L : I → X →ₗ[K] K) (s : I → K) : X →ₗ[K] K := ∑ i, s i • L i

def zeta (C : K → ℝ) (g : I → K → K → ℝ) (s : I → K) : ℝ :=
  ∑ u : I → K, (∏ i, g i (s i) (u i)) * C (∑ i, u i)

def form (M : I → K → D → ℝ) (v : (I → D) → ℝ) (s : I → K) : ℝ :=
  ∑ t, v t * ∏ i, M i (s i) (t i)

def test (C : K → ℝ) (L : I → X →ₗ[K] K) (g : I → K → K → ℝ)
    (M : I → K → D → ℝ) (v : (I → D) → ℝ) (w : X →ₗ[K] K) (x : X) : ℝ :=
  ∑ s : I → K × K,
    (∏ i, g i (s i).1 (s i).2) * (form M v (fun i => (s i).1))^2 *
    C ((∑ i, ((s i).1 * L i x + (s i).2)) - w x)

omit [DecidableEq I] in
lemma delta (C : K → ℝ) (mean : ∑ a, C a = 0) (d : K)
    (A B : X →ₗ[K] K) [Decidable (A=B)] :
    (∑ x, C (A x + d - B x)) =
      if A=B then (Fintype.card X : ℝ) * C d else 0 := by
  split
  next e =>
    subst B
    simp
  next ne =>
    simp_rw [show ∀ x, A x + d - B x = (A-B) x + d from fun _ => by
      rw [LinearMap.sub_apply]; ring]
    exact translated_zero C mean d (A-B) (sub_ne_zero.mpr ne)

def combine : ((I → K) × (I → K)) ≃ (I → K × K) where
  toFun t i := (t.1 i,t.2 i)
  invFun s := (fun i => (s i).1, fun i => (s i).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma test_sum (C : K → ℝ) (mean : ∑ a, C a = 0)
    (L : I → X →ₗ[K] K) (g : I → K → K → ℝ) (M : I → K → D → ℝ)
    (v : (I → D) → ℝ) (w : X →ₗ[K] K) [DecidableEq (X →ₗ[K] K)] :
    (∑ x, test C L g M v w x) =
      ∑ s, if total L s = w then (Fintype.card X : ℝ) * zeta C g s * (form M v s)^2
        else 0 := by
  unfold test
  rw [sum_comm,← combine.sum_comp,Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro s
  simp only [combine,Equiv.coe_fn_mk,← mul_sum,sum_add_distrib]
  have va (x : X) : ∑ i, s i * L i x = total L s x := by
    simp [total,LinearMap.sum_apply]
  simp_rw [va,delta C mean]
  split
  next e =>
    simp only [e,if_true,zeta,mul_sum,sum_mul]
    apply Fintype.sum_congr
    intro u
    ring
  next n => simp [n]

lemma detect (C : K → ℝ) (mean : ∑ a, C a = 0)
    (L : I → X →ₗ[K] K) (g : I → K → K → ℝ) (M : I → K → D → ℝ)
    (pos : ∀ s, 0 < zeta C g s) (v : (I → D) → ℝ) (w : X →ₗ[K] K) :
    (∃ s, total L s = w ∧ form M v s ≠ 0) ↔ 0 < ∑ x, test C L g M v w x := by
  classical
  rw [test_sum C mean]
  have p : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨s,h,n⟩
    apply sum_pos'
    · intro t _
      split
      · exact (mul_nonneg (mul_pos p (pos t)).le (sq_nonneg _))
      exact le_rfl
    exact ⟨s,mem_univ _,by rw [if_pos h]; exact mul_pos (mul_pos p (pos _)) (sq_pos_of_ne_zero n)⟩
  intro h
  by_contra no
  apply not_le_of_gt h
  apply sum_nonpos
  intro s _
  split
  next e =>
    have z : form M v s = 0 := by by_contra ne; exact no ⟨s,e,ne⟩
    simp [z]
  exact le_rfl

omit [Fintype X] in
lemma kill_test (C : K → ℝ) (L : I → X →ₗ[K] K) (g : I → K → K → ℝ)
    (M : I → K → D → ℝ) (v : (I → D) → ℝ) (w : X →ₗ[K] K) (x : X) (i : I)
    (hi : ∀ d e t, ∑ a : K × K, g i a.1 a.2 * M i a.1 d * M i a.1 e *
      C (a.1 * L i x + a.2 + t) = 0) :
    test C L g M v w x = 0 := by
  let f (r t : I → D) (s : I → K × K) :=
    v r * v t * ((∏ j, g j (s j).1 (s j).2 * M j (s j).1 (r j) * M j (s j).1 (t j)) *
      C ((∑ j, ((s j).1 * L j x + (s j).2)) - w x))
  have hz (r t : I → D) : ∑ s, f r t s = 0 := by
    unfold f
    rw [← mul_sum]
    simp only [sub_eq_add_neg]
    rw [kill_factor C (fun j (a : K × K) => g j a.1 a.2 * M j a.1 (r j) * M j a.1 (t j))
      (fun j a => a.1 * L j x + a.2) i (hi (r i) (t i)), mul_zero]
  have he (s : I → K × K) : (∏ j, g j (s j).1 (s j).2) *
      (form M v (fun j => (s j).1))^2 *
      C ((∑ j, ((s j).1 * L j x + (s j).2)) - w x) = ∑ r, ∑ t, f r t s := by
    simp only [form, pow_two, sum_mul_sum, mul_sum, sum_mul]
    apply Fintype.sum_congr
    intro r
    apply Fintype.sum_congr
    intro t
    simp only [f, prod_mul_distrib]
    ring
  unfold test
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [sum_comm]
  exact sum_eq_zero fun t _ => hz r t

def Bal (C : K → ℝ) (b : K) (u : K → D → ℝ) (g : K → K → ℝ) : Prop :=
  ∀ d e t, ∑ a : K × K, g a.1 a.2 * u a.1 d * u a.1 e *
      C (a.1 * b + a.2 + t) = 0

lemma move_at (C : K → ℝ) (mean : ∑ a, C a = 0) (L : I → X →ₗ[K] K)
    (R : X →ₗ[K] K) (b : I → K)
    (hit : ∀ x, R x ≠ 0 → ∃ i, L i x = b i)
    (g : I → K → K → ℝ) (M : I → K → D → ℝ)
    (hc : ∀ i, Bal C (b i) (M i) (g i))
    (pos : ∀ s, 0 < zeta C g s) (v : (I → D) → ℝ) (w : X →ₗ[K] K) (c : K) :
    (∃ s, total L s = w + c • R ∧ form M v s ≠ 0) ↔
    (∃ s, total L s = w ∧ form M v s ≠ 0) := by
  rw [detect C mean L g M pos,detect C mean L g M pos]
  have eq (x : X) : test C L g M v (w+c • R) x = test C L g M v w x := by
    by_cases h0 : R x = 0
    · simp [test,h0]
    obtain ⟨i,hi⟩ := hit x h0
    have hz (t : X →ₗ[K] K) : test C L g M v t x = 0 :=
      kill_test C L g M v t x i (by rw [hi]; exact hc i)
    rw [hz,hz]
  rw [Fintype.sum_congr _ _ eq]

#print axioms detect
#print axioms move_at
end
end AJT.Weights.Path.Sector
