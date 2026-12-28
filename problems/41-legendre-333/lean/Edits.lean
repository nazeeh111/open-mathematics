import Legendre

/-! Weighted inequalities for changing sign pairs. The input words x,y
need not have any symmetry. The target satisfies the full sign equations.
All sums on a set of changed positions count ordered pairs. -/
namespace Legendre.Edits

open Finset
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def changed (x u : G → ℤ) : Finset G := univ.filter fun i => x i ≠ u i

def flip (x : G → ℤ) (s : Finset G) (i : G) : ℤ :=
  if i ∈ s then -x i else x i

def entry (w x : G → ℤ) (i j : G) : ℤ := w (j-i) * x i * x j

def energy (w x : G → ℤ) : ℤ := ∑ i, ∑ j, entry w x i j

def gain (w x : G → ℤ) (s : Finset G) : ℤ := ∑ i ∈ s, ∑ j, entry w x i j

def reward (w x : G → ℤ) (s : Finset G) : ℤ :=
  gain w x s - ∑ i ∈ s, ∑ j ∈ s, entry w x i j

def cap (w x : G → ℤ) (s : Finset G) (m : ℤ) : ℤ :=
  gain w x s + m * s.card * (s.card - 1 : ℤ)

def balanced (x : G → ℤ) (s : Finset G) : Prop :=
  2 * (s.filter fun i => x i = 1).card = s.card

omit [Fintype G] [DecidableEq G] in
theorem symmetry (w x : G → ℤ) (he : ∀ i, w (-i) = w i) (i j : G) :
    entry w x i j = entry w x j i := by
  have h := he (j-i)
  rw [neg_sub] at h
  unfold entry
  rw [h]
  ring

omit [DecidableEq G] in
theorem energy_corr (w x : G → ℤ) :
    energy w x = ∑ s, w s * corr x s := by
  calc
    _ = ∑ i, ∑ s, entry w x i (i+s) :=
      sum_congr rfl fun i _ => (Equiv.sum_comp (Equiv.addLeft i) (entry w x i)).symm
    _ = ∑ s, ∑ i, entry w x i (i+s) := sum_comm
    _ = _ := by
      simp only [corr, mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro i _
      simp [entry, mul_assoc]

omit [AddCommGroup G] [DecidableEq G] in
theorem radius_parity (x u : G → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hs : ∑ i, x i = ∑ i, u i) :
    balanced x (changed x u) := by
  have h : 2 * (2 * (((changed x u).filter fun i => x i = 1).card : ℤ) -
      ((changed x u).card : ℤ)) = 0 := by
    calc
      _ = ∑ i ∈ changed x u, (2 * (2 * (if x i = 1 then 1 else 0) - 1) : ℤ) := by
        rw [← mul_sum, sum_sub_distrib, ← mul_sum]
        simp [← sum_filter]
      _ = ∑ i, (x i-u i) := by
        rw [changed, sum_filter]
        apply sum_congr rfl
        intro i _
        rcases hx i with h | h <;> rcases hu i with k | k <;> norm_num [h,k]
      _ = _ := by rw [sum_sub_distrib, hs, sub_self]
  unfold balanced
  omega

omit [AddCommGroup G] in
theorem reconstruction (x u : G → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hu : ∀ i, u i = 1 ∨ u i = -1) : flip x (changed x u) = u := by
  funext i
  rcases hx i with a | a <;> rcases hu i with b | b <;> norm_num [changed, flip, a, b]

theorem difference (w x : G → ℤ) (s : Finset G) (he : ∀ i, w (-i) = w i) :
    energy w x - energy w (flip x s) = 4 * reward w x s := by
  have e : (∑ i, ∑ j ∈ s, entry w x i j) = gain w x s := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symmetry w x he j i
  have f : (∑ i ∈ s, ∑ j, entry w x i j) = gain w x s := rfl
  calc
    _ = 2 * (∑ i ∈ s, ∑ j, entry w x i j) + 2 * (∑ i, ∑ j ∈ s, entry w x i j) -
          4 * (∑ i ∈ s, ∑ j ∈ s, entry w x i j) := by
      unfold energy
      have r (f : G → ℤ) : (∑ i ∈ s, f i) = ∑ i, if i ∈ s then f i else 0 := by
        rw [← sum_filter]
        simp
      rw [← sum_sub_distrib, r (fun i => ∑ j, entry w x i j),
          r (fun i => ∑ j ∈ s, entry w x i j), mul_sum, mul_sum, mul_sum,
          ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [r (fun j => entry w x i j)]
      by_cases a : i ∈ s
      · simp only [a, if_true, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        by_cases b : j ∈ s <;> simp [entry, flip, a, b] <;> ring
      · simp only [a, if_false, mul_zero, zero_add, sub_zero, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        by_cases b : j ∈ s <;> simp [entry, flip, a, b]
        ring
    _ = _ := by
      rw [e, f, reward]
      ring

theorem insertion (w x : G → ℤ) (s : Finset G) (i : G) (hi : i ∉ s)
    (he : ∀ j, w (-j) = w j) (hz : w 0 = 0) :
    reward w x (insert i s) =
      reward w x s + (∑ j, entry w x i j) - 2 * ∑ j ∈ s, entry w x i j := by
  have diag : entry w x i i = 0 := by simp [entry, hz]
  have tr : (∑ j ∈ s, entry w x j i) = ∑ j ∈ s, entry w x i j :=
    sum_congr rfl fun j _ => symmetry w x he j i
  simp only [reward, gain, sum_insert hi, sum_add_distrib, tr, diag]
  ring

omit [DecidableEq G] in
theorem reward_le (w x : G → ℤ) (s : Finset G) (m : ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (hz : w 0 = 0)
    (hw : ∀ i, -m ≤ w i ∧ w i ≤ m) : reward w x s ≤ cap w x s m := by
  classical
  have aux (i : G) (hi : i ∈ s) :
      m - s.card * m ≤ ∑ j ∈ s, entry w x i j := by
    calc
      _ = ∑ j ∈ s, ((if j = i then m else 0) - m) := by
        simp [sum_sub_distrib, hi]
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        by_cases h : j = i
        · subst j
          simp [entry, hz]
        rw [if_neg h, zero_sub]
        have h0 := hw (j-i)
        rcases hx i with v | v <;> rcases hx j with u | u <;>
          simp [entry, v, u] <;> omega
  have h := sum_le_sum aux
  simp only [sum_const, nsmul_eq_mul] at h
  unfold reward cap
  linarith only [h]

abbrev Index := ZMod 333

def need (w x y : Index → ℤ) : ℤ :=
  ∑ d, w d * (corr x d + corr y d + 2)

theorem exact_score (w x y u v : Index → ℤ) (he : ∀ i, w (-i) = w i)
    (hz : w 0 = 0) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (h : IsPair u v) :
    need w x y = 4 * (reward w x (changed x u) + reward w y (changed y v)) := by
  have a := difference w x (changed x u) he
  have b := difference w y (changed y v) he
  rw [reconstruction x u hx (fun i => (h.1 i).1)] at a
  rw [reconstruction y v hy (fun i => (h.1 i).2)] at b
  calc
    _ = (energy w x - energy w u) + (energy w y - energy w v) := by
      simp only [need, energy_corr, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      by_cases h0 : d = 0
      · simp [h0, hz]
      have q := h.2.2.2 d h0
      rw [show corr x d + corr y d + 2 =
            corr x d + corr y d - (corr u d + corr v d) by rw [q]; ring]
      ring
    _ = _ := by rw [a, b, mul_add]

theorem weighted_bound (w x y u v : Index → ℤ) (m : ℤ)
    (he : ∀ i, w (-i) = w i) (hz : w 0 = 0) (hw : ∀ i, -m ≤ w i ∧ w i ≤ m)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (h : IsPair u v) :
    need w x y ≤ 4 * (cap w x (changed x u) m + cap w y (changed y v) m) := by
  rw [exact_score w x y u v he hz hx hy h]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (reward_le w x _ m hx hz hw) (reward_le w y _ m hy hz hw)) (by decide)

/-- A conditional certificate criterion. The finite verification of the
hypothesis for particular x and y is external to the kernel proof. -/
theorem eighteen (x y u v : Index → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1)
    (h : IsPair u v)
    (cert : ∀ s t : Finset Index, balanced x s → balanced y t → s.card + t.card ≤ 16 →
      ∃ w : Index → ℤ, (∀ i, w (-i) = w i) ∧ w 0 = 0 ∧
        4 * (reward w x s + reward w y t) < need w x y) :
    18 ≤ (changed x u).card + (changed y v).card := by
  have a := radius_parity x u hx (fun i => (h.1 i).1) (sx.trans h.2.1.symm)
  have b := radius_parity y v hy (fun i => (h.1 i).2) (sy.trans h.2.2.1.symm)
  by_contra! bad
  have small : (changed x u).card + (changed y v).card ≤ 16 := by
    unfold balanced at a b
    omega
  obtain ⟨w, he, hz, lt⟩ := cert _ _ a b small
  exact (ne_of_lt lt) (exact_score w x y u v he hz hx hy h).symm

end Legendre.Edits
