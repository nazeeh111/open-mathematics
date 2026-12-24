import TripLine

/-! The square map modulo two and the final obstruction modulo four. -/
namespace Legendre.Trip
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1300000

abbrev T := A (Eis (ZMod 2))
local instance cp2 : CharP T 2 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : Eis (ZMod 2)) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ← ZMod.natCast_zmod_eq_zero_iff_dvd]
    constructor
    · exact fun h => congrArg Eis.re h
    · exact fun h => Eis.ext h rfl
local instance : ExpChar T 2 := ExpChar.prime (by decide)

theorem binary_square {a : Eis (ZMod 2)} (h : a^2=0) : a=0 := by
  have r : ∀ x y : ZMod 2, x*x-y*y=0 → x*y+y*x-y*y=0 → x=0 ∧ y=0 := by decide
  rw [pow_two] at h
  have p := r a.re a.im (congrArg Eis.re h) (congrArg Eis.im h)
  exact Eis.ext p.1 p.2

theorem square_coeff (x : T) (i : C) : (x^(2:ℕ)) (2*i) = (x i)^2 := by
  let f : C → T := fun j => single j (x j)
  have e : ∑ j, f j = x := expand x
  have a : x ^ (2:ℕ) = ∑ j, (f j)^2 := by
    conv => lhs; rw [← e]
    exact map_sum (frobenius T 2) f univ
  have test (i j : C) : 2*i=2*j ↔ i=j := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    have z := congrArg (fun a : C => 19*a) h
    simpa only [← mul_assoc,show (19:C)*2=1 by decide,one_mul] using z
  rw [a,coeff_sum]
  simp only [f,AddMonoidAlgebra.single_pow,nsmul_eq_mul,Nat.cast_ofNat,
    AddMonoidAlgebra.single_apply,test,sum_ite_eq',mem_univ,if_true]

theorem even_of_square {x : R} (h : reduce 2 (x^2)=0) : ∃ u : R, x=2*u := by
  rw [map_pow] at h
  apply (reduce_zero 2 x).mp
  ext i : 1
  rw [coeff_zero]
  apply binary_square
  rw [← square_coeff,h,coeff_zero]

theorem letter_even {a : I} (ha : Alphabet a) {b : I} (h : a=2*b) : a=0 := by
  rcases ha with h0|h0
  · exact h0
  rw [h,sq_mul,show normE (2:I)=4 by norm_num [normE]] at h0
  omega

theorem all_even {x : R} (hx : Allowed x) {b : R} (h : x=2*b) : x=0 := by
  ext i : 1
  rw [coeff_zero]
  apply letter_even (hx i) (b:=b i)
  rw [h,coeff_nmul]

theorem off_even {x : R} (hx : Allowed x) {b : R} (h : x=1+2*b) : en x ≤ 1 := by
  have p (i : C) (hi : i ≠ 0) : x i=0 := by
    apply letter_even (hx i) (b:=b i)
    rw [h,coeff_add,coeff_nmul,coeff_one,if_neg hi,zero_add]
  unfold en
  rw [sum_eq_single 0]
  · exact sq_le (hx 0)
  · intro i _ hi
    simp [p i hi,normE]
  · simp

theorem power_obstruction {P Q : R} (hp : Allowed P) (hq : Allowed Q)
    (h : 19 ≤ en P + en Q) (f : R) (eq : P^2-Q^2+4*f=167) : False := by
  have binary : reduce 2 ((P+Q-1)^2)=0 := by
    refine (reduce_zero 2 _).mpr ⟨Q^2 + P*Q-P-Q-2*f+84,?_⟩
    change _ = 2 * _
    linear_combination eq
  obtain ⟨b,hb⟩ := even_of_square binary
  have pe : P=2*(42-b*P+b+b^2-f) := by
    apply nat_cancel 2 (by decide)
    change 2*P=2*(2*(42-b*P+b+b^2-f))
    linear_combination eq - (P-Q-1-2*b) * hb
  have p := all_even hp pe
  rw [p,zero_add] at hb
  have q := off_even hq (b:=b) (by rw [← hb]; ring)
  have e : en P = 0 := by simp [p,en,normE]
  omega

end
end Legendre.Trip
