import Disagreements
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The cyclic binary ring and its two opposite disagreement equations. -/
namespace Legendre.Binary
open Finset
noncomputable section
set_option maxRecDepth 8000

abbrev R := AddMonoidAlgebra F C
def e (i : C) : R := AddMonoidAlgebra.single i 1
def word (f : C → F) : R := ∑ i, AddMonoidAlgebra.single i (f i)
def rev (x : R) : R := word (fun i => x (-i))
def G : R := word (fun _ => 1)
def signs (a : C → ℤ) : R := word (bit a)
def dis (p q : R) (s : C) : R := p + e s * q

instance : CharP R 2 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : F) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ZMod.natCast_zmod_eq_zero_iff_dvd]

theorem coeff_sum (f : C → R) (s : C) :
    (∑ i, f i) s = ∑ i, f i s :=
  Finsupp.finset_sum_apply _ _ _

@[simp] theorem word_apply (f : C → F) (i : C) : word f i = f i := by
  rw [word, coeff_sum]
  simp only [AddMonoidAlgebra.single_apply, sum_ite_eq', mem_univ, if_true]

theorem expand (x : R) : word (fun i => x i) = x := by
  ext i
  exact word_apply _ _

@[simp] theorem e_zero : e 0 = 1 := AddMonoidAlgebra.one_def.symm

@[simp] theorem e_add (i j : C) : e i * e j = e (i+j) := by
  simp only [e, AddMonoidAlgebra.single_mul_single,one_mul]

theorem e_apply (i : C) (x : R) (s : C) : (e i * x) s = x (s-i) := by
  rw [e,AddMonoidAlgebra.single_mul_apply,one_mul,sub_eq_add_neg,add_comm]

theorem times (x y : R) (s : C) :
    (x*y) s = ∑ i, x i * y (s-i) := by
  nth_rw 1 [← expand x,word]
  rw [sum_mul,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm (-i)]

@[simp] theorem rev_apply (x : R) (i : C) : rev x i = x (-i) := word_apply _ _

@[simp] theorem rev_rev (x : R) : rev (rev x) = x := by
  ext i
  simp only [rev_apply, neg_neg]

@[simp] theorem rev_mul (x y : R) : rev (x*y) = rev x * rev y := by
  ext s
  rw [rev_apply,times,times]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  change x i * y (-s-i) = rev x (-i) * rev y (s- -i)
  rw [rev_apply,rev_apply,neg_neg,neg_sub]
  rw [sub_eq_add_neg,sub_eq_add_neg,add_comm (-i)]

@[simp] theorem rev_add (x y : R) : rev (x+y) = rev x + rev y := by
  ext i
  rw [rev_apply]
  change x (-i) + y (-i) = rev x i + rev y i
  rw [rev_apply, rev_apply]

@[simp] theorem rev_zero : rev 0 = 0 := by
  ext i
  simp only [rev_apply,Finsupp.zero_apply]

@[simp] theorem rev_e (i : C) : rev (e i) = e (-i) := by
  ext s
  simp only [rev_apply,e,AddMonoidAlgebra.single_apply]
  have h : (i = -s) ↔ (-i = s) := by
    constructor <;> intro z <;> simpa using congrArg Neg.neg z
  simp only [h]

@[simp] theorem twice (x : R) : x+x=0 := by
  ext i
  exact plus_self _

@[simp] theorem G_apply (s : C) : G s = 1 := word_apply _ _

theorem timesG (x : R) (s : C) : (x*G) s = ∑ i, x i := by simp [times]

@[simp] theorem GG : G * G = G := by
  ext i
  rw [timesG,G_apply]
  simp only [G_apply,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  decide

@[simp] theorem eG (s : C) : e s * G = G := by
  ext i
  rw [e_apply,G_apply,G_apply]

def Data (p q : R) : Prop :=
  p * G = 0 ∧ q * G = 0 ∧ rev p * p + rev q * q = 1 + G

theorem signsG {a : C → ℤ} (ha : ∀ i, a i = 1 ∨ a i = -1) (sa : ∑ i, a i = 1) :
    signs a * G = 0 := by
  ext i
  rw [timesG]
  simp only [signs,word_apply,bit,← Int.cast_sum,neg_sum ha sa,Finsupp.zero_apply]
  decide

theorem data_of_pair {a b : C → ℤ} (h : IsPair a b) : Data (signs a) (signs b) := by
  refine ⟨signsG (fun i => (h.1 i).1) h.2.1,signsG (fun i => (h.1 i).2) h.2.2.1,?_⟩
  ext s
  rw [Finsupp.add_apply,times,times,← sum_add_distrib]
  refine Eq.trans ?_ (Eq.trans (support_count h s) ?_)
  · refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
    intro i
    simp only [Equiv.neg_apply,rev_apply,neg_neg,sub_eq_add_neg,signs,word_apply,add_comm s]
  · rw [Finsupp.add_apply,← e_zero,G_apply,e,AddMonoidAlgebra.single_apply]
    by_cases hs : s = 0
    · simp [hs,plus_self]
    · simp [hs,Ne.symm hs]

theorem Data.shift {p q : R} (h : Data p q) (s : C) : Data p (e s*q) := by
  refine ⟨h.1,by rw [mul_assoc,h.2.1,mul_zero],?_⟩
  rw [rev_mul,rev_e,mul_mul_mul_comm (e (-s)),e_add,neg_add_cancel,e_zero,one_mul,h.2.2]

theorem Data.disG {p q : R} (h : Data p q) (s : C) : dis p q s * G = 0 := by
  rw [dis,add_mul,h.1,mul_assoc,h.2.1,mul_zero,add_zero]

theorem Data.identity {p q : R} (h : Data p q) (s : C) :
    rev (dis p q s) * p + rev (e s*q) * dis p q s = 1 + G := by
  rw [← (h.shift s).2.2,dis,rev_add,add_mul,mul_add]
  rw [← add_assoc,add_assoc (rev p * p),twice,add_zero]

end
end Legendre.Binary
