import Barrier.Cube

/-!
Integer tail bounds by counting tables. Costs, counts and all
rounding inequalities stay in the natural numbers.
-/

open Finset
open scoped BigOperators
open scoped Classical

namespace Direct.Count

variable {X Y Ω J : Type} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype J]



/-- A union bound with a common denominator and without division. -/
theorem union_bound (S : Finset Ω) (f : J → Finset Ω)
    (sub : ∀ w ∈ S, ∃ i, w ∈ f i)
    {A B r : ℕ} (pos : 0 < A) (cost : r * Fintype.card J * B ≤ A)
    (each : ∀ i, A * (f i).card ≤ B * Fintype.card Ω) :
    r*S.card ≤ Fintype.card Ω := by
  have cover : S ⊆ univ.biUnion f := fun w hw => mem_biUnion.mpr ((sub w hw).imp (fun i hi => ⟨mem_univ _,hi⟩))
  have h := sum_le_sum (s := univ) (fun i _ => each i)
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] at h
  have total := (Nat.mul_le_mul_left A ((card_le_card cover).trans card_biUnion_le)).trans h
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [Nat.mul_le_mul_left r total, Nat.mul_le_mul_right (Fintype.card Ω) cost]

theorem moment (w : X → Y → ℕ) (S : Finset (X → Y)) {D : ℕ}
    (lower : ∀ x ∈ S, D ≤ ∏ i, w i (x i)) :
    D*S.card ≤ ∏ i, ∑ y, w i y := by
  have h := sum_le_sum (s := S) (f := fun _ => D) (g := fun x => ∏ i, w i (x i)) lower
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm] at h
  rw [Fintype.prod_sum]
  exact h.trans (sum_le_sum_of_subset (subset_univ S))

/-- Project a uniform table onto a designated set of input rows.
Different rows may have different allowed symbol sets. -/
theorem restrict [DecidableEq X] [DecidableEq Y]
    (S : Finset (X → Y)) (rows : Finset X) (letters : X → Finset Y)
    {m : ℕ} (cap : ∀ x ∈ rows, (letters x).card ≤ m)
    (keep : ∀ f ∈ S, ∀ x ∈ rows, f x ∈ letters x) :
    Fintype.card Y ^ rows.card * S.card ≤
      m ^ rows.card * Fintype.card (X → Y) := by
  let w := fun i y => if i ∈ rows then (if y ∈ letters i then (1:ℕ) else 0) else 1
  have low : ∀ f ∈ S, 1 ≤ ∏ i, w i (f i) := by
    intro f hf
    have ones : ∀ i, w i (f i) = 1 := by
      intro i
      by_cases hi : i ∈ rows
      · simp [w,hi,keep f hf i hi]
      simp [w,hi]
    simp [ones]
  have est := moment w S low
  rw [one_mul, ← Finset.prod_compl_mul_prod rows] at est
  have rest : (∏ i ∈ rowsᶜ, ∑ y, w i y) = Fintype.card Y ^ rowsᶜ.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    simp [w, mem_compl.mp hi]
  have part : (∏ i ∈ rows, ∑ y, w i y) ≤ m ^ rows.card := by
    rw [← prod_const]
    apply Finset.prod_le_prod'
    intro i hi
    simpa [w, hi] using cap i hi
  rw [rest] at est
  have h := Nat.mul_le_mul_left (Fintype.card Y ^ rows.card) (est.trans (Nat.mul_le_mul_left _ part))
  rw [Fintype.card_fun]
  rw [← mul_assoc, ← pow_add, add_comm rows.card, card_compl_add_card] at h
  exact h.trans_eq (mul_comm _ _)

/-- Transfer the rectangular count through an input bijection, so
the sampled function can be written in curried form. -/
theorem restrict_via [DecidableEq X] [DecidableEq Y] (e : Ω ≃ (X → Y))
    (S : Finset Ω) (rows : Finset X) (letters : X → Finset Y)
    {m : ℕ} (cap : ∀ x ∈ rows, (letters x).card ≤ m)
    (keep : ∀ f ∈ S, ∀ x ∈ rows, e f x ∈ letters x) :
    Fintype.card Y ^ rows.card * S.card ≤ m ^ rows.card * Fintype.card Ω := by
  rw [Fintype.card_congr e, ← card_image_of_injective S e.injective]
  apply restrict _ _ letters cap
  intro f hf
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  exact keep x hx

theorem nat_bernoulli (x y n : ℕ) :
    (x + n*y)*x^n ≤ x*(x+y)^n := by
  induction n
  · simp
  rename_i n ih
  rw [pow_succ, pow_succ]
  have up := Nat.mul_le_mul_left (y*x) (Nat.pow_le_pow_left (Nat.le_add_right x y) n)
  linarith only [Nat.mul_le_mul_left x ih, up]

/-- Uniform lower-tail estimate for a single set of density ≥ 1/a.
The sample size is exactly 8*a*h. -/
theorem density_power {N m a h : ℕ} (pos : 0 < N) (cap : m ≤ N)
    (dense : N ≤ m*a) :
    2^(2*h)*(N+(N-m))^(8*a*h) ≤ 2^(8*a*h - 2*h)*N^(8*a*h) := by
  let x := N+(N-m)
  have positive : 0 < x := by dsimp [x]; omega
  have id : x + m = 2*N := by dsimp [x]; omega
  have doubled : 2*x ≤ x + (2*a)*m := by linarith only [dense, id, Nat.zero_le m]
  have h₁ := nat_bernoulli x m (2*a)
  have base : 2*x^(2*a) ≤ (2*N)^(2*a) := by
    apply Nat.le_of_mul_le_mul_left _ positive
    rw [← id]
    linarith only [h₁, Nat.mul_le_mul_right (x^(2*a)) doubled]
  have total := Nat.pow_le_pow_left base (4*h)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow] at total
  have mul : 2*a*(4*h) = 8*a*h := by ring
  rw [mul] at total
  have ha : 1 ≤ a := Nat.pos_of_ne_zero fun he => by simp [he, Nat.not_le.mpr pos] at dense
  have lt : 2*h ≤ 8*a*h := Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := 2*h))
  rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le lt, show 2*h+2*h = 4*h by ring]
  exact total

/-- Lower tail for independent coordinates. A sample is allowed
to use any bijective encoding of the whole product space. -/
theorem density [DecidableEq X] [DecidableEq Y] (e : Ω ≃ (X → Y))
    (U : Finset Y) (S : Finset Ω) {a h : ℕ}
    (pos : 0 < Fintype.card Y)
    (dense : Fintype.card Y ≤ U.card*a) (size : Fintype.card X = 8*a*h)
    (low : ∀ z ∈ S, (univ.filter fun i => e z i ∈ U).card < 2*h) :
    2^(2*h) * S.card ≤ Fintype.card Ω := by
  let w := fun (_ : X) (y : Y) => if y ∈ Uᶜ then (2:ℕ) else 1
  have single : ∀ i, (∑ y, w i y) = Fintype.card Y + (Fintype.card Y - U.card) := by
    intro i
    have point : ∀ y, w i y = 1 + if y ∈ Uᶜ then 1 else 0 := by
      intro y
      by_cases hy : y ∈ U <;> simp [w,hy]
    simp_rw [point]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_univ, sum_boole, filter_mem_eq_inter, univ_inter, card_compl]
  have lower : ∀ f ∈ S.image e, 2^(8*a*h-2*h) ≤ ∏ i, w i (f i) := by
    intro f hf
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    have bad := low z hz
    have count := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => e z i ∈ U)
    rw [card_univ, size] at count
    unfold w
    rw [prod_ite]
    simp only [prod_const_one, mul_one, prod_const]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    simp only [mem_compl]
    omega
  have bound := moment w (S.image e) lower
  simp only [single, prod_const, card_univ, size, card_image_of_injective _ e.injective] at bound
  have step := (Nat.mul_le_mul_left (2^(2*h)) bound).trans (density_power pos (card_le_univ U) dense)
  rw [Fintype.card_congr e,Fintype.card_fun,size]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := 8*a*h-2*h))
  simpa only [mul_left_comm, mul_comm, mul_assoc] using step


theorem fraction [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (e : Ω ≃ (X → Y)) (S : Finset Ω)
    (rows : Finset X) (letters : X → Finset Y)
    {A D : ℕ} (pos : 0 < D) (cap : ∀ x ∈ rows, D * (letters x).card ≤ A * Fintype.card Y)
    (keep : ∀ f ∈ S, ∀ x ∈ rows, e f x ∈ letters x) :
    D^rows.card * S.card ≤ A^rows.card * Fintype.card Ω := by
  let m := A * Fintype.card Y / D
  have limit : ∀ x ∈ rows, (letters x).card ≤ m := fun x hx => (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact cap x hx)
  have full := restrict_via e S rows letters limit keep
  have cut : D*m ≤ A*Fintype.card Y := Nat.mul_div_le _ _
  have factor := Nat.pow_le_pow_left cut rows.card
  rw [mul_pow,mul_pow] at factor
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Fintype.card_pos (α := Y)) (n := rows.card))
  have result := (Nat.mul_le_mul_left (D^rows.card) full).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right (Fintype.card Ω) factor : _ ≤ (A^rows.card * Fintype.card Y^rows.card) * Fintype.card Ω)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using result

end Direct.Count
