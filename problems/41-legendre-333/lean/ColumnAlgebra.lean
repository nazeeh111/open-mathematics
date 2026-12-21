import Legendre
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.CharP.Lemmas

/-! Cyclic column products and the descent modulo 167. -/
namespace Legendre.Col
open Finset
noncomputable section

abbrev C := ZMod 9
abbrev W := C → ℤ
abbrev A (K : Type) [CommRing K] := AddMonoidAlgebra K C

section Algebra
variable {K : Type} [CommRing K]

def encode (f : C → K) : A K := ∑ i, AddMonoidAlgebra.single i (f i)
def reflect (x : A K) : A K := encode (fun i => x (-i))

theorem coeff_add (x y : A K) (i : C) : (x+y) i = x i + y i := rfl

theorem coeff_sum (f : C → A K) (s : C) :
    (∑ i, f i) s = ∑ i, f i s :=
  Finsupp.finset_sum_apply _ _ _

@[simp] theorem encode_apply (f : C → K) (i : C) : encode f i = f i := by
  rw [encode, coeff_sum]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

theorem expand (x : A K) : encode (fun i => x i) = x := by
  ext i
  exact encode_apply _ _

theorem times (x y : A K) (s : C) :
    (x*y) s = ∑ i, x i * y (s-i) := by
  nth_rw 1 [← expand x,encode]
  rw [sum_mul,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm (-i)]

@[simp] theorem reflect_apply (x : A K) (i : C) : reflect x i = x (-i) := encode_apply _ _

@[simp] theorem reflect_reflect (x : A K) : reflect (reflect x) = x := by
  ext i
  simp only [reflect_apply, neg_neg]

@[simp] theorem reflect_mul (x y : A K) : reflect (x*y) = reflect x * reflect y := by
  ext s
  rw [reflect_apply,times,times]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  change x i * y (-s-i) = reflect x (-i) * reflect y (s- -i)
  rw [reflect_apply,reflect_apply,neg_neg,neg_sub]
  rw [sub_eq_add_neg,sub_eq_add_neg,add_comm (-i)]

@[simp] theorem reflect_add (x y : A K) : reflect (x+y) = reflect x + reflect y := by
  ext i
  rw [reflect_apply]
  change x (-i) + y (-i) = reflect x i + reflect y i
  rw [reflect_apply, reflect_apply]


@[simp] theorem reflect_sub (x y : A K) : reflect (x-y) = reflect x - reflect y := by
  ext i
  rw [reflect_apply]
  change x (-i) - y (-i) = reflect x i - reflect y i
  rw [reflect_apply, reflect_apply]

theorem rprod (x y : A K) (s : C) :
    (reflect x * y) s = ∑ i, x i * y (i+s) := by
  rw [times]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  simp only [Equiv.neg_apply,reflect_apply,sub_eq_add_neg,add_comm s]

end Algebra

def test (x y u v : W) (s : C) := ∑ i, (x i * u (i+s) + y i * v (i+s))
def other (x y u v : W) (s : C) :=
  (encode x * encode v - encode y * encode u) s

def Profile (x y : W) :=
  ∀ i, corr x i + corr y i = (if i=0 then 668 else 0) - 74

theorem test_val (x y u v : W) :
    encode (test x y u v) = reflect (encode x)*encode u + reflect (encode y)*encode v := by
  ext s
  simp only [encode_apply, coeff_add, rprod, test, sum_add_distrib]

theorem other_val (x y u v : W) :
    encode (other x y u v) = encode x*encode v - encode y*encode u :=
  expand _

theorem val_corr (x : W) (s : C) :
    (reflect (encode x)*encode x) s = corr x s := by
  simp only [rprod,encode_apply,corr]

theorem norm_product (x y u v : W) :
    reflect (encode (test x y u v))*encode (test x y u v) +
    reflect (encode (other x y u v))*encode (other x y u v) =
    (reflect (encode x)*encode x+reflect (encode y)*encode y) *
    (reflect (encode u)*encode u+reflect (encode v)*encode v) := by
  simp only [test_val, other_val, reflect_mul, reflect_add, reflect_sub, reflect_reflect]
  ring

theorem sum_corr (v : W) : ∑ i, corr v i = (∑ i, v i)^2 := by
  simp only [corr]
  rw [sum_comm, pow_two, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact congrArg (v i * ·) (Equiv.sum_comp (Equiv.addLeft i) v)

theorem det_corr {x y : W} (h : Profile x y) (u v : W) (s : C) :
    corr (test x y u v) s + corr (other x y u v) s =
    668*(corr u s+corr v s)-74*((∑ i, u i)^2+(∑ i, v i)^2) := by
  have r := congrArg (fun f : A ℤ => f s) (norm_product x y u v)
  dsimp only at r
  rw [coeff_add,val_corr,val_corr,times] at r
  rw [r]
  unfold Profile at h
  simp only [coeff_add,val_corr,h,sub_mul,ite_mul,zero_mul,
    sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sub_zero,← mul_sum]
  have a : ∑ i, (corr u (s-i)+corr v (s-i)) = (∑ i, u i)^2+(∑ i, v i)^2 := by
    rw [← sum_corr,← sum_corr,← sum_add_distrib]
    exact Equiv.sum_comp (Equiv.subLeft s) (fun t => corr u t + corr v t)
  rw [a]

abbrev F := ZMod 167
abbrev R := A F
set_option maxRecDepth 20000 in
private theorem prime167 : Nat.Prime 167 := by decide

local instance : CharP R 167 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : F) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ZMod.natCast_zmod_eq_zero_iff_dvd]

local instance : ExpChar R 167 := ExpChar.prime prime167
local instance : ExpChar F 167 := ExpChar.prime prime167

def residue (l : W) : R := encode (fun i => (l i : F))

theorem cube_frob (l : W) :
    residue l ^ ((167:ℕ)^3) = reflect (residue l) := by
  let f := fun i : C => AddMonoidAlgebra.single i (l i : F)
  change iterateFrobenius R 167 3 (∑ i, f i) = ∑ i, AddMonoidAlgebra.single i (residue l (-i))
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  have k : ((167:ℕ)^3) • i = -i := by
    rw [nsmul_eq_mul, show (((167:ℕ)^3 : ℕ) : C) = -1 by decide, neg_one_mul]
  change (AddMonoidAlgebra.single i (l i : F)) ^ ((167:ℕ)^3) =
    AddMonoidAlgebra.single (-i) (residue l (- -i))
  have hh : (l i : F) ^ ((167:ℕ)^3) = (l i : F) :=
    map_intCast (iterateFrobenius F 167 3) _
  rw [AddMonoidAlgebra.single_pow,k,hh,neg_neg,residue,encode_apply]

theorem sixth_frob (l : W) : residue l ^ ((167:ℕ)^6) = residue l := by
  rw [show (167:ℕ)^6 = 167^3 * 167^3 by decide,pow_mul,cube_frob]
  have h : reflect (residue l) = residue (fun i => l (-i)) := by
    ext i
    simp only [reflect_apply,residue,encode_apply]
  rw [h,cube_frob,← h,reflect_reflect]

theorem residues_flat {l : W} (c : ℤ)
    (h : ∀ s, (corr l s : F) = (c : F)) (i j : C) :
    (167:ℤ) ∣ l i - l j := by
  have q : ∀ s, (reflect (residue l) * residue l) s = (c : F) := by
    intro s
    rw [← h s,rprod]
    simp only [residue,encode_apply,corr,Int.cast_sum,Int.cast_mul]
  have big : residue l = residue l ^ ((167:ℕ)^6 - (167^3+1)) *
      (reflect (residue l) * residue l) := by
    rw [← cube_frob, ← pow_succ, ← pow_add,
        show ((167:ℕ)^6 - (167^3+1)) + (167^3+1) = 167^6 by decide, sixth_frob]
  have flat : residue l i = residue l j := by
    rw [big, times,times]
    simp only [q]
  simp only [residue,encode_apply] at flat
  change ((167:ℕ) : ℤ) ∣ l i - l j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub,flat,sub_self]

end
end Legendre.Col
