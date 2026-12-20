import BinaryRing

/-! The inverse relation for the two skew supports in the
one-residue margin problem. We work integrally, retaining
the multiple of two in the product. -/
namespace Legendre.Supports
open Finset
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

abbrev N := ZMod 37
abbrev R := AddMonoidAlgebra ℤ N

def word (f : N → ℤ) : R := ∑ i, AddMonoidAlgebra.single i (f i)
def J : R := word (fun _ => 1)
def occ (f : N → ℤ) : R := word (fun i => f i ^ 2)
def pad (f : N → ℤ) : R := word (fun i => if f i = -1 then 1 else 0)

theorem coeff_sum (f : N → R) (s : N) :
    (∑ i, f i) s = ∑ i, f i s := Finsupp.finset_sum_apply _ _ _

@[simp] theorem word_apply (f : N → ℤ) (i : N) : word f i = f i := by
  rw [word, coeff_sum]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

private theorem expand (x : R) : word (fun i => x i) = x := by
  ext i
  exact word_apply _ _

theorem convolution (x y : R) (s : N) :
    (x*y) s = ∑ i, x i * y (s-i) := by
  nth_rw 1 [← expand x, word]
  rw [sum_mul, coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply, sub_eq_add_neg, add_comm (-i)]

private theorem flip (f : N → ℤ) (c : ℤ) (h : ∀ i, f (-i) = c * f i) (s : N) :
    ((word f)^2) s = c * corr f (-s) := by
  rw [pow_two, convolution, corr, mul_sum]
  apply sum_congr rfl
  intro i _
  have e := h (i + -s)
  rw [← sub_eq_add_neg, neg_sub] at e
  rw [word_apply, word_apply, e]
  ring

private theorem square_J : J^2 = (37:R)*J := by
  ext s
  have t : (37:R) = ∑ _ : N, (1:R) := by simp [N]
  rw [pow_two, convolution, t, sum_mul, coeff_sum]
  simp [J]

private theorem zero_J (f : N → ℤ) (h : ∀ i, f (-i) = - f i) :
    J * word f = 0 := by
  have a := Equiv.sum_comp (Equiv.neg N) f
  change (∑ i, f (-i)) = ∑ i, f i at a
  simp only [h, sum_neg_distrib] at a
  have b : ∑ i, f i = 0 := by omega
  ext s
  rw [mul_comm, convolution]
  simp [J, b]

private theorem lifted (f : N → ℤ) (hf : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1) :
    occ f = word f + 2 * pad f := by
  ext i
  rw [two_mul]
  change occ f i = word f i + (pad f i + pad f i)
  rcases hf i with a|a|a <;> simp [occ, pad, a]

private theorem combine (F G H P Q T : R)
    (eq : H^2 - F^2 - G^2 = 37 - J) (hs : J * (F+G) = 0)
    (part : H = J - 1 - F - G - 2 * (P+Q+T)) :
    ∃ v : R, (1+(F+2*P))*(1+(G+2*Q)) = 1+2*v := by
  let S := P + Q + T
  let v := 9*(1-J) + S*(J-1-F-G-S) + P*(1+G) + Q*(1+F) + 2*P*Q
  let e := (1+(F+2*P))*(1+(G+2*Q))
  have a : 2*e = 2*(1+2*v) := by
    calc
      2*e = 2*(1+2*v) + (H^2-F^2-G^2-(37-J)) - (J^2-37*J) +
          2*(J*(F+G)) := by
            rw [part]
            dsimp [e, v, S]
            ring
      _ = 2*(1+2*v) := by rw [eq, square_J, hs]; ring
  rw [two_mul, two_mul] at a
  refine ⟨v, ?_⟩
  ext i
  have b := congrArg (fun z : R => z i) a
  change e i + e i = (1+2*v : R) i + (1+2*v : R) i at b
  change e i = (1+2*v : R) i
  omega

theorem product (f g h : N → ℤ)
    (sf : ∀ i, f (-i) = -f i) (sg : ∀ i, g (-i) = -g i)
    (eh : ∀ i, h (-i) = h i)
    (hf : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1)
    (hg : ∀ i, g i = -1 ∨ g i = 0 ∨ g i = 1)
    (hh : ∀ i, h i = -1 ∨ h i = 0 ∨ h i = 1)
    (part : occ f + occ g + occ h = J - 1)
    (hc : ∀ i, corr f i + corr g i + corr h i =
      (if i = 0 then 37 else 0) - 1) :
    ∃ v : R, (1+occ f)*(1+occ g) = 1+2*v := by
  have eq : (word h)^2 - (word f)^2 - (word g)^2 = 37 - J := by
    ext i
    have h37 : (37:R) i = (if i = 0 then (37:ℤ) else 0) := by
      rw [show (37:R) = (↑(37:ℕ) : R) by norm_num, AddMonoidAlgebra.natCast_def]
      simp [Finsupp.single_apply, eq_comm]
    change ((word h)^2) i - ((word f)^2) i - ((word g)^2) i = (37:R) i - J i
    rw [flip h 1 (by simpa using eh), flip f (-1) (by simpa using sf),
      flip g (-1) (by simpa using sg), h37, J, word_apply]
    have b := hc (-i)
    simp only [neg_eq_zero] at b
    linarith
  rw [lifted f hf, lifted g hg, lifted h hh] at part
  rw [lifted f hf, lifted g hg]
  apply combine _ _ (word h) _ _ (pad h) eq
  · rw [mul_add, zero_J f sf, zero_J g sg, zero_add]
  · calc
      word h = ((word f + 2*pad f) + (word g + 2*pad g) + (word h + 2*pad h)) -
          word f - word g - 2*(pad f + pad g + pad h) := by ring
      _ = _ := by rw [part]

end
end Legendre.Supports
