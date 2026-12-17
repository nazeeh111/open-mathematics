import Normalize
import BinaryChain

/-! An integer rotation is a product of admissible columns. To keep
all exponents integral we replace z by z^2, and center each delay by
multiplication by z^(-1). -/
namespace DyadicGolay
open GolayDivision Piece RationalGolay
noncomputable section
set_option maxHeartbeats 4000000
set_option Elab.async false

def dyadic (t : ℚ) := ∃ (k : ℕ) (p : ℤ), (k=0 ∨ p%2=1) ∧
    t=(p:ℚ)/(2:ℚ)^k

def rotor (x y : ℤ) (p : 0<x^2+y^2) : Piece :=
  ⟨(x:R),(y:R),(x^2+y^2).toNat,by omega,by
    have n : (((x^2+y^2).toNat:ℕ):R) = ((x^2+y^2:ℤ):R) := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg p.le]
    rw [n,map_intCast,map_intCast]
    push_cast
    ring⟩

lemma rotor_odd (x y : ℤ) (p : 0<x^2+y^2) (h : (x+y)%2=1) :
    Word (rotor x y p) := by
  rw [←Piece.mul_unit (rotor x y p)]
  apply Word.cons _ Word.nil
  right
  constructor
  · change (x^2+y^2).toNat%2=1
    have sq (t : ℤ) : t^2%2=t%2 := by
      rw [pow_two,Int.mul_emod]
      rcases (show t%2=0 ∨ t%2=1 by omega) with e|e <;> rw [e] <;> decide
    have f : (x^2+y^2)%2=1 := by
      rw [Int.add_emod,sq,sq,←Int.add_emod,h]
    omega
  · change IsUnit (red ((x:R)+(y:R)))
    rw [←Int.cast_add,show x+y=(x+y)/2+(x+y)/2+1 by omega,Int.cast_add,Int.cast_add,
      Int.cast_one,red_add,red_add,char_two,zero_add,red_one]
    exact isUnit_one

lemma stage (k : ℕ) (p : ℤ) (h : k=0 ∨ p%2=1) :
    ∃ X, Word X ∧ X.a=(2:R)^k ∧ X.b=(p:R) ∧
       (X.wt:ℚ)=(2^k:ℚ)^2*(1+((p:ℚ)/2^k)^2) := by
  have pos : 0<(2:ℤ)^k := pow_pos (by decide) _
  have sq : 0<((2:ℤ)^k)^2+p^2 := by nlinarith [sq_nonneg p]
  refine ⟨rotor (2^k) p sq,?_,?_,rfl,?_⟩
  · by_cases t : (2^k+p:ℤ)%2=1
    · exact rotor_odd _ _ _ t
    have ep : k=0 := by
      by_contra hn
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ] at t
      omega
    subst k
    simp only [pow_zero] at t
    have odd : p%2=1 := by omega
    let a := (p+1)/2
    let b := (p-1)/2
    have sub : a-b=1 := by unfold a b; omega
    have add : a+b=p := by unfold a b; omega
    have plus : 0<a^2+b^2 := by nlinarith [sq_nonneg (a+b)]
    have q : rotor (2^0) p sq=had*rotor a b plus := by
      apply Piece.ext
      · simp only [mul_a,had_a,had_b,one_mul,map_one]
        change (↑((2:ℤ)^0):R)=(a:R)-b
        rw [←Int.cast_sub,sub,pow_zero]
      · simp only [mul_b,had_a,had_b,one_mul,map_one]
        change (p:R)=(a:R)+b
        rw [←Int.cast_add,add]
      · change (((2:ℤ)^0)^2+p^2).toNat=2*(a^2+b^2).toNat
        have l : ((2:ℤ)^0)^2+p^2=2*(a^2+b^2) := by
          rw [←add,pow_zero,←sub]; ring
        omega
    rw [q]
    exact Word.cons (Or.inl rfl) (rotor_odd _ _ _ (by rwa [add]))
  · change (↑((2:ℤ)^k):R)=(2:R)^k
    push_cast
    rfl
  · change ((((2:ℤ)^k)^2+p^2).toNat:ℚ)=_
    rw [←Int.cast_natCast,Int.toNat_of_nonneg sq.le]
    push_cast
    have nz : (2:ℚ)^k≠0 := pow_ne_zero _ (by decide)
    field_simp

def delay : Piece := ⟨shift (-1),0,1,by decide,by rw [shift_unit,zero_mul,add_zero,Nat.cast_one]⟩

theorem delay_word : Word delay := by
  rw [←Piece.mul_unit delay]
  refine Word.cons (Or.inr ⟨rfl,?_⟩) Word.nil
  change IsUnit (red (shift (-1)+0))
  rw [add_zero]
  exact isUnit_of_mul_eq_one _ (red (rev (shift (-1)))) (by rw [←red_mul,shift_unit,red_one])

lemma int_at (x : ℤ) (y : R) (i : ℤ) : ((x:R)*y) i=x*y i := by
  rw [AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.single_mul_apply,neg_zero,zero_add]
  simp

lemma gate_a (X P : Piece) {k : ℕ} {p : ℤ} (a : X.a=(2:R)^k) (b : X.b=(p:R))
    (i : ℤ) : (delay*(X*P)).a i=2^k*P.a (i+1)-p*P.b (i+1) := by
  have z : (2:R)^k=(((2:ℤ)^k:ℤ):R) := by push_cast; rfl
  have e : (delay*(X*P)).a=shift (-1)*((2:R)^k*P.a-(p:R)*P.b) := by
    rw [mul_a,mul_a,a,b]
    change shift (-1)*(_-rev (p:R)*P.b) - rev (0:R)*_ = _
    rw [map_zero,zero_mul,sub_zero,map_intCast]
  rw [e,shift_at,sub_neg_eq_add,z]
  change ((((2:ℤ)^k:ℤ):R)*P.a) (i+1) - ((p:R)*P.b) (i+1) = _
  rw [int_at,int_at]

lemma gate_b (X P : Piece) {k : ℕ} {p : ℤ} (a : X.a=(2:R)^k) (b : X.b=(p:R))
    (i : ℤ) : (delay*(X*P)).b i=p*P.a (i-1)+2^k*P.b (i-1) := by
  have z : (2:R)^k=(((2:ℤ)^k:ℤ):R) := by push_cast; rfl
  have r : rev (shift (-1))=shift 1 := by
    rw [show rev (shift (-1))=shift (-(-1)) from Finsupp.mapDomain_single,neg_neg]
  have e : (delay*(X*P)).b=shift 1*((p:R)*P.a+(2:R)^k*P.b) := by
    simp only [mul_b,a,b]
    change (0:R)*_ + rev (shift (-1))*(_+rev ((2:R)^k)*P.b) = _
    rw [zero_mul,zero_add,map_pow,map_ofNat,r]
  rw [e,shift_at,z]
  change ((p:R)*P.a) (i-1) + ((((2:ℤ)^k:ℤ):R)*P.b) (i-1) = _
  rw [int_at,int_at]

#print axioms stage
#print axioms delay_word
end
end DyadicGolay
