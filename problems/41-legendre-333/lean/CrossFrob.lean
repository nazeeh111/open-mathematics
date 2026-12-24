import CrossRing

/-! The coefficient shift implementing the prime Frobenius, and the first divisibility step. -/
namespace Legendre.Cross
open Finset
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 10000

variable {n : ℕ} [NeZero n]
omit [NeZero n] in
theorem cast_left {p : ℕ} (hn : n+1=2*p) :
    2*(p:C n) = 1 := by
  have h := congrArg (fun u : ℕ => (u : C n)) hn
  simpa using h.symm

def mulEquiv (k l : C n) (h : k*l=1) : C n ≃ C n where
  toFun x := k*x
  invFun x := l*x
  left_inv x := by dsimp; rw [← mul_assoc,mul_comm l k,h,one_mul]
  right_inv x := by dsimp; rw [← mul_assoc,h,one_mul]

def perm (k l : C n) (h : k*l=1) {K : Type} [CommRing K] : A n K →+* A n K where
  toFun x := encode (fun i => x (k*i))
  map_zero' := by ext i : 1; simp
  map_one' := by
    ext i : 1
    have u : k*i=0 ↔ i=0 := by
      change mulEquiv k l h i = 0 ↔ _
      simpa [mulEquiv] using (mulEquiv k l h).apply_eq_iff_eq (x:=i) (y:=0)
    simp [u]
  map_add' := by intros; ext i : 1; simp
  map_mul' := by
    intro x y
    ext s : 1
    rw [encode_apply,times,times]
    symm
    refine Fintype.sum_equiv (mulEquiv k l h) _ _ ?_
    intro i
    change _ = x (k*i)*y (k*s-k*i)
    rw [encode_apply,encode_apply,mul_sub]

@[simp] theorem perm_apply {K : Type} [CommRing K] (k l : C n) (h : k*l=1) (x : A n K)
    (j : C n) : perm k l h x j = x (k*j) := encode_apply _ _

theorem perm_adj (k l : C n) (h : k*l=1) (x : R n) :
    perm k l h (adj x) = adj (perm k l h x) := by ext i : 1; simp

local instance modChar {p : ℕ} : CharP (A n (ZMod p)) p where
  cast_eq_zero_iff k := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C n) (k : ZMod p) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ZMod.natCast_zmod_eq_zero_iff_dvd]

theorem scalar_frob {p : ℕ} [hp : Fact (Nat.Prime p)] (z : ZMod p) : z^p=z := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  letI : ExpChar (ZMod p) p := ExpChar.prime hp.out
  change frobenius (ZMod p) p z = z
  have a := map_natCast (frobenius (ZMod p) p) z.val
  simpa using a

theorem modFrob {p : ℕ} [hp : Fact (Nat.Prime p)] (k : C n)
    (h : k*(p:C n)=1) (x : A n (ZMod p)) :
    perm k p h x = x ^ p := by
  letI : ExpChar (A n (ZMod p)) p := ExpChar.prime hp.out
  change _ = frobenius (A n (ZMod p)) p x
  nth_rw 2 [← expand x]
  rw [encode,map_sum]
  change (∑ i, single i (x (k*i))) = _
  symm
  refine Fintype.sum_equiv (mulEquiv (p:C n) k ((mul_comm ..).trans h)) _ _ ?_
  intro i
  change (single i (x i) : A n (ZMod p)) ^ p = single (p*i) (x (k*(p*i)))
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul,scalar_frob,← mul_assoc,h,one_mul]

theorem frobReduce {p : ℕ} [Fact (Nat.Prime p)] (k : C n)
    (h : k*(p:C n)=1) (x : R n) :
    reduce p (perm k p h x) = reduce p x ^ p := by
  rw [← modFrob k h]
  ext i : 1
  simp

theorem modFrob_cancel {p : ℕ} [Fact (Nat.Prime p)] (k : C n)
    (h : k*(p:C n)=1) {x : A n (ZMod p)} (g : x ^ p=0) : x=0 := by
  rw [← modFrob k h] at g
  ext i : 1
  have u := congrArg (fun f : A n (ZMod p) => f (p*i)) g
  simpa [← mul_assoc,h] using u

theorem frob_step {p : ℕ} [Fact (Nat.Prime p)] (k : C n)
    (h : k*(p:C n)=1) (x : R n) :
    ∃ u : R n, perm k p h x = x^p + p*u := by
  have a : reduce p (perm k p h x-x^p)=0 := by rw [map_sub,map_pow,frobReduce,sub_self]
  obtain ⟨u,hu⟩ := (reduce_zero p _).mp a
  exact ⟨u,(sub_eq_iff_eq_add'.mp hu)⟩
end
end Legendre.Cross
