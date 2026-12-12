import Counts

/-! Binary identities for a normalized sign pair, including a convolution
inverse when the disagreement pattern is reflection symmetric. -/
namespace Legendre.Binary
open Finset

abbrev C := ZMod 333
abbrev F := ZMod 2

def bit (a : C → ℤ) (i : C) : F := (neg a i : F)
def mask (a b : C → ℤ) (i : C) : F := bit a i + bit b i
def revMask (a b : C → ℤ) (i : C) : F := bit a i + bit b (-i)
def conv (u v : C → F) (s : C) : F := ∑ i, u i * v (s - i)

theorem mask_eq {a b : C → ℤ} (h : IsPair a b) (i : C) :
    mask a b i = if a i = b i then 0 else 1 := by
  rcases (h.1 i).1 with ha|ha <;> rcases (h.1 i).2 with hb|hb <;>
    norm_num [mask,bit,neg,ha,hb]
  all_goals decide

theorem self_count (x : C → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hs : ∑ i, x i = 1) : corr (neg x) 0 = 166 := by
  unfold corr
  refine Eq.trans (sum_congr rfl ?_) (neg_sum hx hs)
  intro i _
  rcases hx i with h|h <;> simp [h,neg]

theorem plus_self (u : F) : u + u = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

theorem support_count {a b : C → ℤ} (h : IsPair a b) (s : C) :
    (∑ i, (bit a i * bit a (i+s) + bit b i * bit b (i+s))) =
    if s = 0 then 0 else 1 := by
  have eqn : (∑ i, (bit a i * bit a (i+s) + bit b i * bit b (i+s))) =
      ((corr (neg a) s + corr (neg b) s : ℤ) : F) := by
    simp only [bit, corr, Int.cast_add, Int.cast_sum, Int.cast_mul, sum_add_distrib]
  rw [eqn]
  split
  · subst s
    rw [self_count a (fun i => (h.1 i).1) h.2.1,
        self_count b (fun i => (h.1 i).2) h.2.2.1]
    decide
  · next hs =>
    rw [(pair_iff_counts h.1 h.2.1 h.2.2.1).mp h s hs]
    decide

theorem combination {a b : C → ℤ} (h : IsPair a b) (s : C) :
    (∑ i, mask a b i * bit a (i+s)) + (∑ i, mask a b (i+s) * bit b i) =
    if s = 0 then 0 else 1 := by
  rw [← sum_add_distrib, ← support_count h s]
  apply sum_congr rfl
  intro i _
  unfold mask
  calc
    _ = (bit a i * bit a (i+s) + bit b i * bit b (i+s)) +
          (bit b i * bit a (i+s) + bit b i * bit a (i+s)) := by ring
    _ = _ := by rw [plus_self, add_zero]

theorem aperiodic {a b : C → ℤ} (h : IsPair a b) (c : C)
    (p : ∀ i, mask a b (i+c) = mask a b i) : c = 0 := by
  by_contra hn
  have ha : (∑ i, mask a b i * bit a (i+c)) = ∑ i, mask a b i * bit a i :=
    calc
      _ = ∑ i, mask a b (i+c) * bit a (i+c) := by simp only [p]
      _ = _ := Equiv.sum_comp (Equiv.addRight c) (fun i => mask a b i * bit a i)
  have x := combination h c
  have y := combination h 0
  simp only [ha,p,if_neg hn] at x
  simp only [add_zero, if_true] at y
  exact zero_ne_one (y.symm.trans x)

theorem inverse {a b : C → ℤ} (h : IsPair a b)
    (sym : ∀ i, mask a b (-i) = mask a b i) (s : C) :
    conv (mask a b) (revMask a b) s = if s = 0 then 0 else 1 := by
  rw [← combination h s]
  unfold conv revMask
  simp only [mul_add, sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
    intro i
    change mask a b i * bit a (s-i) = mask a b (-i) * bit a (-i+s)
    rw [sym, sub_eq_add_neg, add_comm s]
  · refine Fintype.sum_equiv (Equiv.addRight (-s)) _ _ ?_
    intro i
    change mask a b i * bit b (-(s-i)) = mask a b (i + -s + s) * bit b (i + -s)
    rw [neg_sub, ← sub_eq_add_neg, sub_add_cancel]

theorem span {a b : C → ℤ} (h : IsPair a b)
    (sym : ∀ i, mask a b (-i) = mask a b i)
    (u : C → F) (even : ∑ i, u i = 0) :
    ∃ v : C → F, ∀ s, conv (mask a b) v s = u s := by
  refine ⟨fun j => ∑ i, u i * revMask a b (j-i), fun s => ?_⟩
  calc
    _ = ∑ i, u i * conv (mask a b) (revMask a b) (s-i) := by
      unfold conv
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => sum_congr rfl ?_)
      intro j _
      rw [sub_right_comm, mul_left_comm]
    _ = ∑ i, (u i + if s = i then u i else 0) := by
      apply sum_congr rfl
      intro i _
      simp only [inverse h sym, sub_eq_zero]
      by_cases he : s = i
      · simp only [he, if_true, mul_zero, plus_self]
      · simp [he]
    _ = u s := by simp [sum_add_distrib,even]

end Legendre.Binary
