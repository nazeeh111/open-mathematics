import Kernel
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.CharP.Lemmas

namespace Legendre
open Finset

def p37 : ZMod 333 →+ ZMod 37 :=
  (ZMod.castHom (by decide : 37 ∣ 333) (ZMod 37)).toAddMonoidHom

theorem onto37 : Function.Surjective p37 := fun t =>
  ⟨(t.val : ZMod 333), by simp [p37]⟩

theorem bound37 (x : ZMod 333 → ℤ) (hs : ∀ i, x i = 1 ∨ x i = -1) (s : ZMod 37) :
    |project p37 x s| ≤ 9 := by
  let S := univ.filter fun i => p37 i = s
  have hn : S.card = 9 := fibers p37 onto37 9 (by simp [ZMod.card]) s
  calc
    _ = |∑ i ∈ S, x i| := congrArg abs (sum_filter ..).symm
    _ ≤ ∑ i ∈ S, |x i| := abs_sum_le_sum_abs _ _
    _ = ∑ _ ∈ S, (1:ℤ) := sum_congr rfl fun i _ =>
      (hs i).elim (fun e => by simp [e]) (fun e => by simp [e])
    _ = 9 := by simp [hn]

namespace Fourth
abbrev C := ZMod 37
abbrev F := ZMod 167
abbrev R := AddMonoidAlgebra F C

set_option maxRecDepth 20000 in
theorem prime167 : Nat.Prime 167 := by decide

local instance : CharP R 167 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : F) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ZMod.natCast_zmod_eq_zero_iff_dvd]

theorem coeff_sum (f : C → R) (i : C) :
    (∑ j, f j) i = ∑ j, (f j) i :=
  Finsupp.finset_sum_apply _ _ _

noncomputable def word (x : C → ℤ) : R :=
  ∑ i, AddMonoidAlgebra.single i ((x i + 9 : ℤ) : F)

theorem atIndex (x : C → ℤ) (i : C) :
    word x i = ((x i + 9 : ℤ) : F) := by
  rw [word, coeff_sum]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

def times6 : Equiv.Perm C where
  toFun x := 6*x
  invFun x := 31*x
  left_inv x := by simp only [← mul_assoc, show (31:C)*6 = 1 by decide, one_mul]
  right_inv x := by simp only [← mul_assoc, show (6:C)*31 = 1 by decide, one_mul]

theorem even37 {x : C → ℤ} (fx : ∀ i, x (6*i) = x i) (i : C) : x (-i) = x i := by
  have h : 6*(6*i) = -i := by rw [← mul_assoc, show (6:C)*6 = -1 by decide, neg_one_mul]
  rw [← h, fx, fx]

local instance : ExpChar R 167 := ExpChar.prime prime167
local instance : ExpChar F 167 := ExpChar.prime prime167

theorem frob {x : C → ℤ} (fx : ∀ i, x (6*i) = x i) : word x ^ ((167:ℕ)^9) = word x := by
  let f := fun i : C => AddMonoidAlgebra.single i ((x i + 9 : ℤ) : F)
  change iterateFrobenius R 167 9 (∑ i, f i) = ∑ i, f i
  rw [map_sum]
  refine Fintype.sum_equiv times6 _ f ?_
  intro i
  have k : ((167:ℕ)^9) • i = (6:C)*i := by
    rw [nsmul_eq_mul, show (((167:ℕ)^9 : ℕ) : C) = 6 by decide]
  change (AddMonoidAlgebra.single i ((x i + 9 : ℤ) : F)) ^ ((167:ℕ)^9) =
    AddMonoidAlgebra.single (6*i) ((x (6*i) + 9 : ℤ) : F)
  have hh : ((x i + 9 : ℤ) : F) ^ ((167:ℕ)^9) = ((x i + 9 : ℤ) : F) :=
    map_intCast (iterateFrobenius F 167 9) _
  rw [AddMonoidAlgebra.single_pow, k, hh, fx]

theorem coefficient {x : C → ℤ} (hx : (∑ i, x i) = 1)
    (fx : ∀ i, x (6*i) = x i) (s : C) :
    (word x ^ 2) s = ((corr x s + 3015 : ℤ) : F) := by
  have shift : (∑ i, x (i+s)) = 1 := (Equiv.sum_comp (Equiv.addRight s) x).trans hx
  have expand : ∑ i, (x i + 9)*(x (i+s)+9) = corr x s + 3015 := by
    simp only [add_mul, mul_add, sum_add_distrib, ← mul_sum, ← sum_mul,
      hx, shift, sum_const, card_univ, ZMod.card, corr]
    ring
  rw [sq, show word x * word x =
      ∑ i, AddMonoidAlgebra.single i ((x i + 9 : ℤ) : F) * word x from sum_mul ..,
      coeff_sum, ← expand, Int.cast_sum]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  change (AddMonoidAlgebra.single i ((x i + 9 : ℤ) : F) * word x) s =
    (((x (-i) + 9)*(x (-i+s)+9) : ℤ) : F)
  rw [AddMonoidAlgebra.single_mul_apply, atIndex, even37 fx, Int.cast_mul]

theorem kill (u v : R) (hu : u ^ ((167:ℕ)^9) = u) (hv : v ^ ((167:ℕ)^9) = v)
    (rel : u^2 + v^2 = 0) : u = 0 := by
  let k : ℕ := (167^9+1)/2
  have even : Even k := ⟨k/2, by decide⟩
  have ex : 2*k = 167^9+1 := by decide
  have up : (u^2)^k = u^2 := by rw [← pow_mul, ex, pow_succ, hu, sq]
  have vp : (v^2)^k = v^2 := by rw [← pow_mul, ex, pow_succ, hv, sq]
  have e : u^2 = v^2 := by
    calc
      _ = (u^2)^k := up.symm
      _ = (-v^2)^k := congrArg (· ^ k) (eq_neg_of_add_eq_zero_left rel)
      _ = (v^2)^k := even.neg_pow _
      _ = v^2 := vp
  have zero : u^2 = 0 := by
    rw [← e, ← two_mul] at rel
    have twice : (84:R)*2 = 1 := by
      rw [show (84:R)*2 = ((168:ℕ) : R) by norm_num, AddMonoidAlgebra.natCast_def,
        show ((168:ℕ) : F) = 1 by decide, AddMonoidAlgebra.one_def]
    have eqn := congrArg ((84:R) * ·) rel
    simpa only [← mul_assoc, twice, one_mul, mul_zero] using eqn
  calc
    u = u ^ ((167:ℕ)^9) := hu.symm
    _ = u^2 * u^(167^9-2 : ℕ) := by rw [← pow_add, show 2+(167^9-2:ℕ)=167^9 by decide]
    _ = 0 := by rw [zero, zero_mul]

theorem impossible {x y : C → ℤ} (hx : (∑ i, x i) = 1) (hy : (∑ i, y i) = 1)
    (bx : ∀ i, |x i| ≤ 9)
    (h : ∀ s, corr x s + corr y s = (if s = 0 then 668 else 0) - 18)
    (fx : ∀ i, x (6*i) = x i) (fy : ∀ i, y (6*i) = y i) : False := by
  have rel : word x ^ 2 + word y ^ 2 = 0 := by
    apply Finsupp.ext
    intro i
    change (word x ^ 2) i + (word y ^ 2) i = (0:F)
    rw [coefficient hx fx, coefficient hy fy, ← Int.cast_add,
      show corr x i + 3015 + (corr y i + 3015) =
        (if i = 0 then 668 else 0) - 18 + 6030 by linarith [h i]]
    split <;> decide
  have z := kill _ _ (frob fx) (frob fy) rel
  have bad : ∀ i, x i = -9 := by
    intro i
    have e : ((x i + 9 : ℤ) : F) = 0 := (atIndex x i).symm.trans (by rw [z]; rfl)
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
    have v := abs_le.mp (bx i)
    omega
  simp [bad, ZMod.card] at hx

end Fourth
end Legendre
