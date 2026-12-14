import OddEnergy

/-! Subtracting a shifted coordinate vector of weight d squared. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


variable {f : Frame} {a b p q : R}

lemma energy_adjust (a : R) (d : ℕ) (i s : ℤ) (hs : s=1 ∨ s= -1) :
    energy (a-(d:R)*atom i s) =
        energy a+(d:ℤ)^2-2*d*s*a i := by
  unfold energy
  rw [map_sub,map_mul,map_natCast,flip_atom]
  rw [show (a-(d:R)*atom i s)*(rev a-(d:R)*atom (-i) s)=
          a*rev a+(d:R)*((d:R)*(atom i s*atom (-i) s))-
          (d:R)*(atom i s*rev a+a*atom (-i) s) by ring]
  change (a*rev a) 0+((d:R)*((d:R)*(atom i s*atom (-i) s))) 0-
    ((d:R)*(atom i s*rev a+a*atom (-i) s)) 0=_
  rw [scalar,scalar,scalar,AddMonoidAlgebra.single_mul_single,add_neg_cancel,
    AddMonoidAlgebra.single_apply,if_pos rfl]
  change (a*rev a) 0+_-(d:ℤ)*((atom i s*rev a) 0+(a*atom (-i) s) 0)=_
  rw [AddMonoidAlgebra.single_mul_apply,AddMonoidAlgebra.mul_single_apply,
    rev_apply,add_zero,neg_neg,zero_sub,neg_neg]
  rcases hs with rfl|rfl <;> ring

lemma adjust_left (h : good f a b) (i s : ℤ) :
    good f (a-(f.d:R)*atom i s) b := by
  unfold good
  rw [show f.X*b-f.Y*(a-(f.d:R)*atom i s)=
    f.X*b-f.Y*a+(f.d:R)*(f.Y*atom i s) by ring]
  exact dvd_add h (dvd_mul_right _ _)

lemma adjust_right (h : good f a b) (i s : ℤ) :
    good f a (b-(f.d:R)*atom i s) := by
  unfold good
  rw [show f.X*(b-(f.d:R)*atom i s)-f.Y*a=
    f.X*b-f.Y*a-(f.d:R)*(f.X*atom i s) by ring]
  exact dvd_sub h (dvd_mul_right _ _)

lemma adjust_left_mass (m : mass a b=2*f.d)
    (i s : ℤ) (hs : s=1 ∨ s= -1) :
    mass (a-(f.d:R)*atom i s) b=(f.d:ℤ)^2+2*f.d*(1-s*a i) := by
  unfold mass at *
  rw [energy_adjust a _ i s hs]
  linarith

lemma adjust_right_mass (m : mass a b=2*f.d)
    (i s : ℤ) (hs : s=1 ∨ s= -1) :
    mass a (b-(f.d:R)*atom i s)=(f.d:ℤ)^2+2*f.d*(1-s*b i) := by
  unfold mass at *
  rw [energy_adjust b _ i s hs]
  linarith

lemma at_most (h : good f a b) {x : ℤ} (m : mass a b=(f.d:ℤ)^2+2*f.d*(1-x)) :
    x≤1 := by
  have odd : mass a b%2=1 := by
    have z : (f.d:ℤ)^2%2=1 := by
      rw [sq,Int.mul_emod,show (f.d:ℤ)%2=1 by have:=f.odd;omega]
      decide
    rw [m,mul_assoc (2:ℤ)]
    omega
  have low:=odd_mass h odd
  by_contra bad
  have t:=mul_pos f.positive (show 0<x-1 by omega)
  nlinarith

theorem minimal_ternary (h : good f a b) (m : mass a b=2*f.d) :
    ternary a ∧ ternary b := by
  constructor
  · intro i
    have l:=at_most (adjust_left h i 1) (adjust_left_mass m i 1 (Or.inl rfl))
    have r:=at_most (adjust_left h i (-1)) (adjust_left_mass m i (-1) (Or.inr rfl))
    omega
  · intro i
    have l:=at_most (adjust_right h i 1) (adjust_right_mass m i 1 (Or.inl rfl))
    have r:=at_most (adjust_right h i (-1)) (adjust_right_mass m i (-1) (Or.inr rfl))
    omega

lemma occupied_sign {x : R} (hx : ternary x) {i : ℤ} (hi : i∈x.support) :
    x i=1 ∨ x i= -1 := by
  have h:=Finsupp.mem_support_iff.mp hi
  have :=hx i
  omega

theorem project.change_first (t : project f a b p q)
    (m : mass a b=2*f.d) (i : ℤ) (hi : i∈a.support) :
    ternary (p-rev f.X*atom i (a i)) ∧ ternary (q+f.Y*atom i (a i)) := by
  have hs:=occupied_sign (minimal_ternary t.good m).1 hi
  have v : project f (a-(f.d:R)*atom i (a i)) b
      (p-rev f.X*atom i (a i)) (q+f.Y*atom i (a i)) := by
    constructor
    · rw [mul_sub (f.d:R),←t.first];ring
    · rw [mul_add (f.d:R),←t.second];ring
  apply v.minimal
  rw [adjust_left_mass m _ _ hs]
  rcases hs with h|h <;> rw [h] <;> ring

theorem project.change_second (t : project f a b p q)
    (m : mass a b=2*f.d) (i : ℤ) (hi : i∈b.support) :
    ternary (p-rev f.Y*atom i (b i)) ∧ ternary (q-f.X*atom i (b i)) := by
  have hs:=occupied_sign (minimal_ternary t.good m).2 hi
  have v : project f a (b-(f.d:R)*atom i (b i))
      (p-rev f.Y*atom i (b i)) (q-f.X*atom i (b i)) := by
    constructor
    · rw [mul_sub (f.d:R),←t.first];ring
    · rw [mul_sub (f.d:R),←t.second];ring
  apply v.minimal
  rw [adjust_right_mass m _ _ hs]
  rcases hs with h|h <;> rw [h] <;> ring

#print axioms minimal_ternary
#print axioms project.change_first
#print axioms project.change_second
end
end GolayShort
