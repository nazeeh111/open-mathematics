import TripEis

/-! Cyclic convolution over the Eisenstein integers and over their residues. -/
namespace Legendre.Trip
open Finset Eis
noncomputable section
set_option maxHeartbeats 1000000
abbrev C := ZMod 37
abbrev A (K : Type) [CommRing K] := AddMonoidAlgebra K C
abbrev R := A I

section Algebra
variable {K : Type} [CommRing K]

def encode (f : C → K) : A K := ∑ i, AddMonoidAlgebra.single i (f i)

theorem coeff_add (x y : A K) (i : C) : (x+y) i = x i + y i := rfl

theorem coeff_sum (f : C → A K) (s : C) :
    (∑ i, f i) s = ∑ i, f i s :=
  Finsupp.finset_sum_apply _ _ _

@[simp] theorem encode_apply (f : C → K) (i : C) : encode f i = f i := by
  rw [encode, coeff_sum]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

theorem expand (x : A K) : encode (fun i => x i) = x := by
  ext i : 1
  exact encode_apply _ _

theorem times (x y : A K) (s : C) :
    (x*y) s = ∑ i, x i * y (s-i) := by
  nth_rw 1 [← expand x,encode]
  rw [sum_mul,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm (-i)]

@[simp] theorem coeff_sub (x y : A K) (i : C) : (x-y) i = x i - y i := rfl
@[simp] theorem coeff_neg (x : A K) (i : C) : (-x) i = -x i := rfl
@[simp] theorem coeff_zero (i : C) : (0 : A K) i = 0 := rfl
@[simp] theorem coeff_scalar (n : ℕ) (i : C) : (n : A K) i = if i=0 then (n : K) else 0 := by
  simp only [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_apply, eq_comm (a := (0:C))]
@[simp] theorem coeff_num (n : ℕ) [n.AtLeastTwo] (i : C) :
    (ofNat(n) : A K) i = if i=0 then ofNat(n) else 0 := coeff_scalar n i
@[simp] theorem coeff_one (i : C) : (1 : A K) i = if i=0 then 1 else 0 := by
  simpa using (coeff_scalar (K:=K) 1 i)

@[simp] theorem coeff_smul (n : ℕ) (x : A K) (i : C) :
    ((n : A K)*x) i = n*x i := by
  rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_mul_apply,neg_zero,zero_add]
@[simp] theorem coeff_nmul (n : ℕ) [n.AtLeastTwo] (x : A K) (i : C) :
    ((ofNat(n) : A K)*x) i = ofNat(n)*x i := coeff_smul n x i

def total : A K →+* K where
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

def adj : A (Eis K) →+* A (Eis K) where
  toFun x := encode (fun i => conjugate (x (-i)))
  map_zero' := by ext i : 1; simp
  map_one' := by ext i : 1; simp
  map_add' := by intros; ext i : 1; simp [coeff_add]
  map_mul' := by
    intro x y
    apply Finsupp.ext
    intro s
    rw [encode_apply,times,times,map_sum]
    refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
    intro i
    simp only [Equiv.neg_apply,encode_apply,neg_neg, map_mul]
    rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, add_comm (-i)]

@[simp] theorem adj_apply (x : A (Eis K)) (i : C) :
    adj x i = conjugate (x (-i)) := encode_apply _ _

@[simp] theorem adj_adj (x : A (Eis K)) : adj (adj x) = x := by
  ext i : 1
  simp only [adj_apply, neg_neg, conj_conj]

@[simp] theorem total_adj (x : A (Eis K)) : total (adj x) = conjugate (total x) := by
  change ∑ i, adj x i = conjugate (∑ i, x i)
  rw [map_sum]
  simp only [adj_apply]
  exact Equiv.sum_comp (Equiv.neg C) (fun t => conjugate (x t))

theorem val_prod (x y : A (Eis K)) (s : C) :
    (adj x * y) s = ∑ i, conjugate (x i) * y (i+s) := by
  rw [times]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  simp only [Equiv.neg_apply,adj_apply,sub_eq_add_neg,add_comm s]
end Algebra

def en (x : R) := ∑ i, normE (x i)
def Allowed (x : R) := ∀ i, Alphabet (x i)
theorem en_nn (x : R) : 0 ≤ en x := sum_nonneg (fun _ _ => sq_nn _)
theorem en_le {x : R} (hx : Allowed x) : en x ≤ 37 := by
  calc
    _ ≤ ∑ _ : C, (1 : ℤ) := sum_le_sum fun i _ => sq_le (hx i)
    _ = _ := by simp [ZMod.card,C]

theorem en_zero {x : R} (h : en x = 0) : x = 0 := by
  ext i : 1
  exact (sq_eq _).mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nn (x i))).mp h i (mem_univ i))

theorem re_sum {α : Type} [Fintype α] (f : α → I) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  let h : I →+ ℤ := ⟨⟨fun z => z.re, rfl⟩, fun _ _ => rfl⟩
  exact map_sum h f univ

theorem val_en (x : R) : ((x*adj x) 0).re = en x := by
  rw [times,re_sum]
  simp only [adj_apply,zero_sub, neg_neg, sq_re, en]

theorem en_sq {x y : R} {c : ℕ} (h : x*adj x+y*adj y=(c:R)) :
    en x+en y=(c:ℤ) := by
  have r := congrArg (fun f : R => (f 0).re) h
  simpa only [coeff_add, add_re, val_en, coeff_scalar, if_true, nat_re, Int.cast_id] using r

theorem total_en {x y : R} {c : ℕ} (h : x*adj x+y*adj y=(c:R)) :
    normE (total x)+normE (total y)=(c:ℤ) := by
  have r := congrArg (fun f : R => (total f).re) h
  simpa only [map_add, map_mul, total_adj, map_natCast, add_re, sq_re, nat_re] using r

theorem nat_cancel {a b : R} (n : ℕ) (hn : n ≠ 0) (h : (n:R)*a=(n:R)*b) : a=b := by
  apply Finsupp.ext
  intro i
  have q := congrArg (fun f : R => f i) h
  dsimp at q
  rw [coeff_smul,coeff_smul] at q
  have q1 := congrArg Eis.re q
  have q2 := congrArg Eis.im q
  have hv : (n:ℤ) ≠ 0 := by exact_mod_cast hn
  apply Eis.ext
  · apply mul_left_cancel₀ hv
    simpa using q1
  · apply mul_left_cancel₀ hv
    simpa using q2

end
end Legendre.Trip
