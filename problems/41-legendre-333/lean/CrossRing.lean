import Legendre
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.CharP.Lemmas

/-! Convolution and coefficient reduction in any positive length. -/
namespace Legendre.Cross
open Finset
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 4000
abbrev C (n : ℕ) := ZMod n
abbrev A (n : ℕ) (K : Type) [CommRing K] := AddMonoidAlgebra K (C n)
abbrev R (n : ℕ) := A n ℤ
variable {n₀ : ℕ} [NeZero n₀] {K : Type} [CommRing K]

def encode (f : (C n₀) → K) : A n₀ K := ∑ i, AddMonoidAlgebra.single i (f i)

omit [NeZero n₀] in
@[simp] theorem coeff_add (x y : A n₀ K) (i : (C n₀)) : (x+y) i = x i + y i := rfl

theorem coeff_sum (f : (C n₀) → A n₀ K) (s : (C n₀)) :
    (∑ i, f i) s = ∑ i, f i s :=
  Finsupp.finset_sum_apply _ _ _

@[simp] theorem encode_apply (f : (C n₀) → K) (i : (C n₀)) : encode f i = f i := by
  rw [encode, coeff_sum]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

theorem expand (x : A n₀ K) : encode (fun i => x i) = x := by
  ext i : 1
  exact encode_apply _ _

theorem times (x y : A n₀ K) (s : (C n₀)) :
    (x*y) s = ∑ i, x i * y (s-i) := by
  nth_rw 1 [← expand x,encode]
  rw [sum_mul,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm (-i)]

omit [NeZero n₀] in
@[simp] theorem coeff_sub (x y : A n₀ K) (i : (C n₀)) : (x-y) i = x i - y i := rfl
omit [NeZero n₀] in
@[simp] theorem coeff_neg (x : A n₀ K) (i : (C n₀)) : (-x) i = -x i := rfl
omit [NeZero n₀] in
@[simp] theorem coeff_zero (i : (C n₀)) : (0 : A n₀ K) i = 0 := rfl
omit [NeZero n₀] in
@[simp] theorem coeff_scalar (n : ℕ) (i : (C n₀)) : (n : A n₀ K) i = if i=0 then (n : K) else 0 := by
  simp only [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_apply, eq_comm (a := (0:(C n₀)))]
omit [NeZero n₀] in
@[simp] theorem coeff_num (n : ℕ) [n.AtLeastTwo] (i : (C n₀)) :
    (ofNat(n) : A n₀ K) i = if i=0 then ofNat(n) else 0 := coeff_scalar n i
omit [NeZero n₀] in
@[simp] theorem coeff_one (i : (C n₀)) : (1 : A n₀ K) i = if i=0 then 1 else 0 := by
  simpa using (coeff_scalar (K:=K) 1 i)

omit [NeZero n₀] in
@[simp] theorem coeff_smul (n : ℕ) (x : A n₀ K) (i : (C n₀)) :
    ((n : A n₀ K)*x) i = n*x i := by
  rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_mul_apply,neg_zero,zero_add]
omit [NeZero n₀] in
@[simp] theorem coeff_nmul (n : ℕ) [n.AtLeastTwo] (x : A n₀ K) (i : (C n₀)) :
    ((ofNat(n) : A n₀ K)*x) i = ofNat(n)*x i := coeff_smul n x i

def total : A n₀ K →+* K where
  toFun x := ∑ i, x i
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp [coeff_add,sum_add_distrib]
  map_mul' := by
    intro x y
    simp only [times]
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    simpa using Equiv.sum_comp (Equiv.subRight i) (fun t => x i * y t)

def adj : A n₀ K →+* A n₀ K where
  toFun x := encode (fun i => (x (-i)))
  map_zero' := by ext i : 1; simp
  map_one' := by ext i : 1; simp
  map_add' := by intros; ext i : 1; simp [coeff_add]
  map_mul' := by
    intro x y
    apply Finsupp.ext
    intro s
    rw [encode_apply,times,times]
    refine Fintype.sum_equiv (Equiv.neg (C n₀)) _ _ ?_
    intro i
    simp only [Equiv.neg_apply,encode_apply,neg_neg]
    rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, add_comm (-i)]

@[simp] theorem adj_apply (x : A n₀ K) (i : (C n₀)) :
    adj x i = (x (-i)) := encode_apply _ _

@[simp] theorem adj_adj (x : A n₀ K) : adj (adj x) = x := by
  ext i : 1
  simp only [adj_apply, neg_neg]


def delta (i : C n₀) : A n₀ K := single i 1

omit [NeZero n₀] in
@[simp] theorem delta_shift (i : C n₀) (x : A n₀ K) (s : C n₀) : ((delta i : A n₀ K)*x) s = x (s-i) := by
  rw [delta,AddMonoidAlgebra.single_mul_apply,one_mul,sub_eq_add_neg,add_comm]

omit [NeZero n₀] in
@[simp] theorem delta_sum (i j : C n₀) :
    delta i * delta j = (delta (i+j) : A n₀ K) := by
  simp only [delta,AddMonoidAlgebra.single_mul_single,one_mul]

def reduce (p : ℕ) : R n₀ →+* A n₀ (ZMod p) where
  toFun x := encode (fun i => (x i : ZMod p))
  map_zero' := by ext i : 1; simp
  map_one' := by ext i : 1; simp
  map_add' := by intros; ext i : 1; simp
  map_mul' := by intro x y; ext i : 1; simp [times]

@[simp] theorem reduce_apply (p : ℕ) (x : R n₀) (i : C n₀) :
    reduce p x i = (x i : ZMod p) := encode_apply _ _
@[simp] theorem reduce_adj (p : ℕ) (x : R n₀) :
    reduce p (adj x) = adj (reduce p x) := by ext i : 1; simp

theorem reduce_zero (p : ℕ) (x : R n₀) :
    reduce p x = 0 ↔ ∃ u : R n₀, x = p*u := by
  constructor
  · intro h
    have d (i : C n₀) : (p:ℤ) ∣ x i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using congrArg (fun f : A n₀ (ZMod p) => f i) h
    choose u hu using d
    refine ⟨encode u, ?_⟩
    ext i : 1
    rw [coeff_smul,encode_apply,hu]
  · rintro ⟨u,rfl⟩
    ext i : 1
    rw [reduce_apply,coeff_smul,coeff_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right _ _

omit [NeZero n₀] in
theorem cancel_int {p : ℕ} (hp : 0 < p) {x y : R n₀} (h : p*x=p*y) : x=y := by
  ext i : 1
  have g := congrArg (fun f : R n₀ => f i) h
  simp only [coeff_smul] at g
  exact mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.ne') g

def G : A n₀ K := encode (fun _ => 1)

@[simp] theorem G_apply (i : C n₀) : (G : A n₀ K) i = 1 := encode_apply _ _
@[simp] theorem adj_G : adj G = (G : A n₀ K) := by ext i : 1; simp

theorem full_mul (x : A n₀ K) (s : C n₀) : (x*(G : A n₀ K)) s = ∑ i, x i := by
  simp [times]
end
end Legendre.Cross
