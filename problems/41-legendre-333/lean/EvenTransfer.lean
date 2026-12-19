import SkewTransfer
import BinaryRing

/-! Transfer of the multiplier 10 at length 111 from an even word's
correlation to the word. The seventh-power map iterated three times
acts on the indices by 10. -/
namespace Legendre.EvenTransfer
open Finset
noncomputable section
set_option maxRecDepth 8000
abbrev N := ZMod 111
abbrev F := ZMod 7
abbrev R := AddMonoidAlgebra F N

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : CharP R 7 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : N) (n : F) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ZMod.natCast_zmod_eq_zero_iff_dvd]

def word (f : N → F) : R := ∑ i, AddMonoidAlgebra.single i (f i)

theorem coeff_sum (f : N → R) (s : N) :
    (∑ i, f i) s = ∑ i, f i s :=
  Finsupp.finset_sum_apply _ _ _

@[simp] theorem word_apply (f : N → F) (i : N) : word f i = f i := by
  rw [word, coeff_sum]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

theorem expand (x : R) : word (fun i => x i) = x := by
  ext i
  exact word_apply _ _

theorem convolution (x y : R) (s : N) :
    (x*y) s = ∑ i, x i * y (s-i) := by
  nth_rw 1 [← expand x, word]
  rw [sum_mul, coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply, sub_eq_add_neg, add_comm (-i)]

theorem frob (x : R) (i : N) : (x^343) (10*i) = x i := by
  have hc : (((7:ℕ)^3 : ℕ) : N) = 10 := by decide
  have hf : ∀ a : F, a ^ ((7:ℕ)^3) = a := by decide
  have cancel (j : N) : (10:N)*j = 10*i ↔ j = i :=
    ⟨SkewTransfer.ten_unit.mul_left_cancel, fun e => congrArg (10*·) e⟩
  nth_rw 1 [← expand x, word]
  rw [show (343:ℕ) = 7^3 by decide, sum_pow_char_pow, coeff_sum]
  simp only [AddMonoidAlgebra.single_pow, nsmul_eq_mul, hc, hf,
    AddMonoidAlgebra.single_apply, cancel, sum_ite_eq', mem_univ, if_true]

theorem cycle (x : R) : ((x^343)^343)^343 = x := by
  ext i
  have h : (10:N)*(10*(10*i)) = i := by
    rw [← mul_assoc, ← mul_assoc, show (10:N)*10*10 = 1 by decide, one_mul]
  calc
    _ = (((x^343)^343)^343) (10*(10*(10*i))) := by rw [h]
    _ = x i := by rw [frob, frob, frob]

theorem odd_power (x : R) : x^343 = x*(x^2)^171 := by
  rw [← pow_mul, ← pow_succ']

theorem inherit_square (x : R) (h : (x^2)^343 = x^2) : x^343 = x := by
  have v (y : R) : (y^343)^2 = (y^2)^343 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have q := (v x).trans h
  have r : ((x^343)^343)^2 = x^2 := by rw [v, q, h]
  have p : (x^2)^171 * ((x^2)^171 * (x^2)^171) = (x^2)^171 := by
    rw [← pow_add, ← pow_add, show (171+(171+171):ℕ) = 343+170 by decide,
      pow_add, h, ← pow_succ']
  calc
    _ = x*(x^2)^171 := odd_power _
    _ = x*((x^2)^171 * ((x^2)^171 * (x^2)^171)) := by rw [p]
    _ = ((x^343)^343)^343 := by
      rw [odd_power ((x^343)^343), r, odd_power (x^343), q, odd_power x,
        mul_assoc, mul_assoc]
    _ = x := cycle x

theorem inherit_corr (a : N → ℤ) (ha : ∀ i, a (-i) = a i)
    (bd : ∀ i, -3 ≤ a i ∧ a i ≤ 3)
    (h : ∀ s, corr a (10*s) = corr a s) : Fixed a 10 := by
  let x := word (fun i => (a i : F))
  have hx (i : N) : x i = (a i : F) := word_apply _ _
  have val (s : N) : (x^2) s = (corr a (-s) : F) := by
    rw [pow_two, convolution, corr, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    have t : a (s-i) = a (i + -s) := by
      rw [← ha (s-i), neg_sub, sub_eq_add_neg]
    rw [hx, hx, Int.cast_mul, t]
  have inv : (x^2)^343 = x^2 := by
    ext i
    let j := 100*i
    have eq : (10:N)*j = i := by
      rw [show j = 100*i from rfl, ← mul_assoc, show (10:N)*100=1 by decide, one_mul]
    calc
      _ = ((x^2)^343) (10*j) := by rw [eq]
      _ = (x^2) (10*j) := by rw [frob, val, val, ← mul_neg (10:N) j, h]
      _ = (x^2) i := by rw [eq]
  intro i
  have e := frob x i
  rw [inherit_square x inv, hx, hx] at e
  have z := (ZMod.intCast_eq_intCast_iff_dvd_sub (a (10*i)) (a i) 7).mp e
  change (7:ℤ) ∣ a i - a (10*i) at z
  have b := bd i
  have c := bd (10*i)
  omega

theorem transfer {a b : N → ℤ} (h : Relaxation a b)
    (ha : ∀ i, a (-i) = a i) (hb : Fixed b 10) : Fixed a 10 := by
  have cb (s : N) : corr b (10*s) = corr b s := by
    unfold corr
    symm
    refine Fintype.sum_equiv (Units.mulLeft SkewTransfer.ten_unit.unit) _ _ ?_
    intro i
    change b i * b (i+s) = b (↑SkewTransfer.ten_unit.unit * i) *
      b (↑SkewTransfer.ten_unit.unit * i + 10*s)
    rw [SkewTransfer.ten_unit.unit_spec, ← mul_add, hb i, hb (i+s)]
  apply inherit_corr a ha
  · intro i
    have z := (h.1 a (by simp)).2 i
    omega
  intro s
  have u := h.2 (10*s)
  have v := h.2 s
  have z : 10*s=0 ↔ s=0 := by
    conv_lhs => rhs; rw [← mul_zero (10:N)]
    exact ⟨SkewTransfer.ten_unit.mul_left_cancel, fun e => congrArg (10*·) e⟩
  simp only [z, cb] at u
  linarith

end
end Legendre.EvenTransfer
