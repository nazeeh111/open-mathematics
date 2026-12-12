import Legendre

/-! An integer comparison for the negative-support certificate checker. -/
namespace Legendre
open Finset

def neg (x : ZMod 333 → ℤ) (i : ZMod 333) : ℤ :=
  if x i = -1 then 1 else 0

theorem bit_rep {x : ZMod 333 → ℤ} (hx : ∀ i, x i = 1 ∨ x i = -1) (i : ZMod 333) :
    x i = 1 - 2 * neg x i :=
  (hx i).elim (fun h => by norm_num [neg,h]) (fun h => by norm_num [neg,h])

theorem neg_sum {x : ZMod 333 → ℤ} (hx : ∀ i, x i = 1 ∨ x i = -1)
    (total : ∑ i, x i = 1) : ∑ i, neg x i = 166 := by
  have h : (∑ i, x i) = ∑ i, (1 - 2 * neg x i) :=
    sum_congr rfl fun i _ => bit_rep hx i
  rw [total, sum_sub_distrib, ← mul_sum] at h
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  omega

theorem bit_corr {x : ZMod 333 → ℤ} (hx : ∀ i, x i = 1 ∨ x i = -1)
    (total : ∑ i, x i = 1) (s : ZMod 333) :
    corr x s = 4 * corr (neg x) s - 331 := by
  have eq : corr x s = ∑ i,
      (4 * (neg x i * neg x (i+s)) - 2 * neg x i - 2 * neg x (i+s) + 1) :=
    sum_congr rfl fun i _ => by
      rw [bit_rep hx i, bit_rep hx (i+s)]
      ring
  have ht : ∑ i, neg x (i+s) = 166 :=
    (Equiv.sum_comp (Equiv.addRight s) (neg x)).trans (neg_sum hx total)
  rw [eq, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ht, neg_sum hx total]
  simp only [corr, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem pair_iff_counts {a b : ZMod 333 → ℤ}
    (sign : ∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1))
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) :
    IsPair a b ↔ ∀ s, s ≠ 0 → corr (neg a) s + corr (neg b) s = 165 := by
  have ca := bit_corr (fun i => (sign i).1) sa
  have cb := bit_corr (fun i => (sign i).2) sb
  constructor
  · intro h s hs
    have p := h.2.2.2 s hs
    rw [ca,cb] at p
    omega
  · intro h
    refine ⟨sign,sa,sb,fun s hs => ?_⟩
    rw [ca,cb]
    have t := h s hs
    omega

end Legendre
