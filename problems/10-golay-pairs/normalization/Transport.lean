import LaurentDiv

/-! Integral algebra for transport between parity directions. The
identities have a signed version over an arbitrary commutative ring.
The divisibility lemma is over the integer Laurent ring. -/
namespace GolayNormalization
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

section Transfer
variable {K : Type*} [CommRing K]
variable {a b c d x y l p r E H J : K}

/-- In characteristic two take c and d to be the reversals of a
and b, x and y the two delay monomials, and l the determinant. -/
theorem masks (det : a*c+b*d=l) (mirror : a+x*b-x*y*c+y*d=J) :
    (a+x*b)*(a+y*d)-J*a=x*y*l := by
  rw [←det,←mirror]
  ring

theorem transport (det : a*c+b*d=l) (mirror : a+x*b-x*y*c+y*d=J)
    (first : a*p-d*r=E) (second : b*p+c*r=H) :
    (y*p+r)*(a+x*b)=J*r+y*(E+x*H) ∧
    (x*H+E)*(a+y*d)=J*E+x*l*(r+y*p) := by
  rw [←det,←mirror,←first,←second]
  constructor <;> ring
end Transfer

/-- Endpoint arithmetic. If the two output orders differ, the
reversed equation has nonzero relative displacement. Its two
orders then equal the smaller of zero and that displacement. -/
theorem orders {L F G e h : ℤ} (pos : 1≤e ∧ 1≤h)
    (total : e+h=L+F-G)
    (back : e≠h → L-h=min 0 (e-h)) (tie : e=h → 0<L-h) :
    (e=h ∧ 2*e=L+F-G ∧ 2≤L+F-G ∧ L>F-G) ∨
    (e=L ∧ h=F-G ∧ e<h) ∨ (h=L ∧ e=F-G ∧ h<e) := by
  by_cases v : e=h
  · have := tie v
    exact Or.inl ⟨v,by omega,by omega,by omega⟩
  have := back v
  omega

/-- Cancellation exponents on the two sides of an odd target. -/
theorem cut {a b t : ℕ} (balance : a+b=2*t) (l : t≤a) (r : t≤b) :
    a=t ∧ b=t := by omega

theorem transition {a b v t : ℕ} (old : 2≤a) (new : 2≤b)
    (bound : v≤4) (balances : a+v=b+2*t) (left : t≤a) :
    t<a ∨ (a=2 ∧ b=2 ∧ v=4 ∧ t=2) := by omega

open GolayDivision

lemma star_dvd {n : ℕ} {x : R} (h : (n:R) ∣ x) : (n:R) ∣ rev x := by
  obtain ⟨k,rfl⟩:=h
  exact ⟨rev k,by rw [map_mul,map_natCast]⟩

/-- Two row solutions of the same convolution. Both entries of the
first row of the product with the adjoint are divisible by n, even
for a composite modulus. -/
theorem kernel {n : ℕ} {x y u v f g : R} (lead : starter x)
    (norm : (n:R) ∣ x*rev x+y*rev y)
    (left : (n:R) ∣ u*x+v*y) (right : (n:R) ∣ f*x+g*y) :
    (n:R) ∣ u*rev f+v*rev g ∧ (n:R) ∣ v*f-u*g := by
  constructor
  · apply cancel_head lead
    have back:=star_dvd right
    rw [map_add,map_mul,map_mul] at back
    have h : (n:R) ∣ rev x*(x*(u*rev f+v*rev g)) := by
      rw [show rev x*(x*(u*rev f+v*rev g)) =
        (u*x+v*y)*(rev f*rev x) -
        (rev f*rev x+rev g*rev y)*(v*y) +
        (x*rev x+y*rev y)*(v*rev g) by ring]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_left left _)
        (dvd_mul_of_dvd_left back _)) (dvd_mul_of_dvd_left norm _)
    have t:=star_dvd h
    rw [map_mul,double_rev] at t
    simpa only [double_rev] using star_dvd (cancel_head lead t)
  · apply cancel_head lead
    rw [show x*(v*f-u*g)=(f*x+g*y)*v-(u*x+v*y)*g by ring]
    exact dvd_sub (dvd_mul_of_dvd_left right _) (dvd_mul_of_dvd_left left _)

/-- The quotient of two rows in the kernel has the claimed
norm as a Laurent polynomial, before taking its constant term. -/
theorem ratio {u v f g c d : R} (w : u*rev u+v*rev v=20)
    (one : u*rev f+v*rev g=4*c) (two : v*f-u*g=4*d) :
    4*(c*rev c+d*rev d)=5*(f*rev f+g*rev g) := by
  have gram : (u*rev f+v*rev g)*rev (u*rev f+v*rev g) +
      (v*f-u*g)*rev (v*f-u*g) =
      (u*rev u+v*rev v)*(f*rev f+g*rev g) := by
    simp only [map_add,map_sub,map_mul,double_rev]
    ring
  rw [one,two,w,map_mul,map_mul,map_ofNat] at gram
  apply scalar_cancel (n:=4) (by decide)
  push_cast
  convert gram using 1 <;> ring

#print axioms ratio
#print axioms masks
#print axioms transport
#print axioms orders
#print axioms cut
#print axioms transition
#print axioms kernel
end
end GolayNormalization
