import BinaryRing

/-! Each nonzero even vector in the convolution kernel has
period 111 or 333. No hypothesis on a sign stabilizer is used. -/
namespace Legendre.Binary
open Finset
noncomputable section
set_option maxRecDepth 8000

instance : Finite R := Finite.of_equiv (C → F)
  (Finsupp.equivFunOnFinite : (C →₀ F) ≃ (C → F)).symm

theorem cardR : Nat.card R = 2^333 := by
  have z := Nat.card_congr (Finsupp.equivFunOnFinite : (C →₀ F) ≃ (C → F))
  change Nat.card R = Nat.card (C → F) at z
  rw [z,Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp only [ZMod.card]

def ann (d : R) : AddSubgroup R := (AddMonoidHom.mulLeft d).ker
def kernel (d : R) := ann d ⊓ ann G
def per (r : C) := ann (e r - 1)
def proj : R := 1 + e 111 + e 222

theorem inA (x d : R) : x ∈ ann d ↔ d*x=0 := Iff.rfl
theorem inK (x d : R) : x ∈ kernel d ↔ d*x=0 ∧ G*x=0 := Iff.rfl

theorem inP (x : R) (r : C) : x ∈ per r ↔ e r*x=x := by
  rw [per,inA,sub_mul,one_mul,sub_eq_zero]

theorem mult_ann {x d : R} (h : x ∈ ann d) (y : R) : x*y ∈ ann d := by
  rw [inA,← mul_assoc,(inA x d).mp h,zero_mul]

theorem mult_k {x d : R} (h : x ∈ kernel d) (y : R) : x*y ∈ kernel d :=
  ⟨mult_ann h.1 y,mult_ann h.2 y⟩

theorem per_mul {x : R} {r : C} (h : x ∈ per r) (u : C) : x ∈ per (u*r) := by
  have a : ∀ n : ℕ, x ∈ per ((n:C)*r) := by
    intro n
    rw [inP]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← e_add,mul_assoc,(inP x r).mp h,ih]
  simpa using a u.val

theorem pow_kill {a x : R} (h : a*x=0) {m : ℕ} (hm : 0<m) : a^m*x=0 := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ k => rw [pow_succ,mul_assoc,h,mul_zero]

theorem frobenius_expand (x : R) (n : ℕ) :
    x ^ (2^n : ℕ) = ∑ i, AddMonoidAlgebra.single ((2:C)^n * i) (x i) := by
  let f := fun i : C => AddMonoidAlgebra.single i (x i)
  calc
    _ = iterateFrobenius R 2 n (∑ i, f i) :=
      congrArg (fun z : R => z^(2^n : ℕ)) (expand x).symm
    _ = _ := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      change (AddMonoidAlgebra.single i (x i))^(2^n : ℕ) = _
      have v : (x i) ^ (2^n : ℕ) = x i := by
        have h : ∀ a : F, a^2=a := by decide
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ,pow_mul,ih,h]
      rw [AddMonoidAlgebra.single_pow,v,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem sq_zero {x : R} (h : x*x=0) : x=0 := by
  have v := pow_kill h (m:=2^36-1) (by decide)
  rw [← pow_succ,show (2^36-1:ℕ)+1=2^36 by decide,frobenius_expand,
    show (2:C)^36=1 by decide] at v
  simp only [one_mul] at v
  exact (expand x).symm.trans v

theorem rev_sum (d : R) : rev d = ∑ i, AddMonoidAlgebra.single (-i) (d i) := by
  unfold rev word
  exact Fintype.sum_equiv (Equiv.neg C) _ _ (fun i => by simp)

theorem flipped {d x : R} (h : d*x=0) {r : C} (perx : x ∈ per r)
    (n : ℕ) (u : C) (eq : (2:C)^n = -1 + u*r) : rev d * x = 0 := by
  have v := pow_kill h (m:=2^n) (by exact Nat.two_pow_pos _)
  rw [frobenius_expand,sum_mul] at v
  rw [rev_sum,sum_mul]
  refine Eq.trans (sum_congr rfl ?_) v
  intro i _
  have a : e ((i*u)*r)*x=x := (inP x _).mp (per_mul perx (i*u))
  rw [eq, show (-1+u*r)*i = -i+(i*u)*r by ring]
  calc
    _ = AddMonoidAlgebra.single (-i) (d i) * (e ((i*u)*r)*x) := congrArg _ a.symm
    _ = _ := by rw [← mul_assoc,e,AddMonoidAlgebra.single_mul_single,mul_one]

theorem Data.elim {p q x : R} {s : C} (h : Data p q)
    (hx : x ∈ kernel (dis p q s)) (hr : rev (dis p q s)*x=0) : x=0 := by
  have a := congrArg (· * x) (h.identity s)
  dsimp only at a
  rw [add_mul,mul_right_comm _ p x,hr,zero_mul,mul_assoc,
    (inK x _ |>.mp hx).1,mul_zero,zero_add,add_mul,one_mul,(inK x _ |>.mp hx).2,add_zero] at a
  exact a.symm

theorem Data.per9 {p q x : R} {s : C} (h : Data p q)
    (hx : x ∈ kernel (dis p q s)) (hp : x ∈ per 9) : x=0 :=
  h.elim hx (flipped ((inK x _).mp hx).1 hp 3 1 (by decide))

theorem Data.per37 {p q x : R} {s : C} (h : Data p q)
    (hx : x ∈ kernel (dis p q s)) (hp : x ∈ per 37) : x=0 :=
  h.elim hx (flipped ((inK x _).mp hx).1 hp 18 2 (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem periods : ∀ r : C, r=0 ∨ r=111 ∨ r=222 ∨ (9*r^35)*r=9 ∨ (37*r^5)*r=37 := by
  decide

theorem Data.stab {p q x : R} {s r : C} (h : Data p q)
    (hx : x ∈ kernel (dis p q s)) (hp : x ∈ per r) (ne : x ≠ 0) :
    r=0 ∨ r=111 ∨ r=222 := by
  rcases periods r with a|a|a|a|a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr a)
  · exact absurd (h.per9 hx (a ▸ per_mul hp (9*r^35))) ne
  · exact absurd (h.per37 hx (a ▸ per_mul hp (37*r^5))) ne

end
end Legendre.Binary
