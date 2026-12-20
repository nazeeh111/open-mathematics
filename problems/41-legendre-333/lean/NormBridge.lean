import Mathlib.Tactic.Ring

namespace Legendre.NormBridge

/-! Algebra behind the two norm congruences at three. A pair represents
the coefficients of 1 and w, with w² + w + 1 = 0. A triple (a,b,c)
is one row of coefficients at exponents t,t+3,t+6. -/

variable {R : Type} [CommRing R]

abbrev E (R : Type) := R × R
abbrev Row (R : Type) := R × R × R

def eval (a : Row R) : E R := (a.1 - a.2.2, a.2.1 - a.2.2)
def total (a : Row R) : R := a.1 + a.2.1 + a.2.2

def addE (x y : E R) : E R := (x.1+y.1, x.2+y.2)

def mul (x y : E R) : E R :=
  (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1 - x.2*y.2)

def rot (x : E R) : E R := (-x.2, x.1 - x.2)
def cube (x : E R) : E R := mul (mul x x) x
def norm (x : E R) : R := x.1^2 - x.1*x.2 + x.2^2
def triple (x y z : E R) : E R := addE (addE x (rot y)) (rot (rot z))
def negThree (x : E R) : E R := (-3*x.1, -3*x.2)

/-- The relative norm for the three conjugates of a ninth root over w. -/
def upper (a b c : Row R) : E R :=
  addE (triple (cube (eval a)) (cube (eval b)) (cube (eval c)))
    (negThree (rot (mul (mul (eval a) (eval b)) (eval c))))

def lower (x y z : R) : E R := (x-z, y-z)
def Q (x y z : R) : R := x*y+y*z+z*x
def Y (x y z : R) : R := x+y+z
def P (x y z : R) : R := norm (lower x y z)

theorem lower_norm (x y z : R) : P x y z = Y x y z ^ 2 - 3 * Q x y z := by
  simp only [P, lower, norm, Y, Q]
  ring

private def res (x : E R) (s : R) : Prop := ∃ t : R, x.1+x.2 = s+3*t

private lemma res_mul {x y : E R} {a b : R} (hx : res x a) (hy : res y b) :
    res (mul x y) (a*b) := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  refine ⟨r*b + a*s + 3*r*s - x.2*y.2, ?_⟩
  simp only [mul]
  calc
    _ = (x.1+x.2)*(y.1+y.2) - 3*x.2*y.2 := by ring
    _ = _ := by rw [hr,hs]; ring

private lemma res_eval (x : Row R) : res (eval x) (total x) := by
  refine ⟨-x.2.2, ?_⟩
  simp only [eval, total]
  ring

private lemma res_rot {x : E R} {a : R} (h : res x a) : res (rot x) a := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r-x.2, ?_⟩
  simp only [rot]
  calc
    _ = x.1+x.2 - 3*x.2 := by ring
    _ = _ := by rw [hr]; ring

/-- Congruence modulo 3(1-w). -/
def Close (x y : E R) : Prop :=
  ∃ r s : R, x.1 = y.1 + 3*r ∧ x.2 = y.2 - 3*r + 9*s

private theorem close_add {x x' y y' : E R} (h : Close x x') (k : Close y y') :
    Close (addE x y) (addE x' y') := by
  obtain ⟨a,b,h1,h2⟩ := h
  obtain ⟨c,d,k1,k2⟩ := k
  refine ⟨a+c,b+d,?_,?_⟩
  · change x.1 + y.1 = (x'.1 + y'.1) + _
    rw [h1,k1]
    ring
  · change x.2 + y.2 = (x'.2 + y'.2) - _ + _
    rw [h2,k2]
    ring

private theorem close_rot {x y : E R} (h : Close x y) : Close (rot x) (rot y) := by
  obtain ⟨a,b,h1,h2⟩ := h
  refine ⟨a-3*b,a-2*b,?_,?_⟩ <;> simp only [rot,h1,h2] <;> ring

private theorem close_neg {x : E R} {a : R} (h : res x a) :
    Close (negThree x) (-3*a,0) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨a-x.1,-r,?_,?_⟩
  · simp only [negThree]
    ring
  · simp only [negThree]
    calc
      _ = -3*(x.1+x.2) + 3*x.1 := by ring
      _ = _ := by rw [hr]; ring

private theorem close_cube (a : Row R) :
    Close (cube (eval a)) ((total a)^3,0) := by
  let x := (eval a).1
  let y := (eval a).2
  let z := a.2.2
  have eq : total a = x+y+3*z := by
    simp only [x,y,z,eval,total]
    ring
  let t := -x*y^2 - (x+y)^2*z - 3*(x+y)*z^2 - 3*z^3
  refine ⟨3*t-x*y*(x-y),t,?_,?_⟩ <;> rw [eq] <;>
    simp only [cube,mul,t,x,y] <;> ring

def middle (x y z : R) : E R := lower (x^3-3*x*y*z) (y^3) (z^3)

theorem upper_close (a b c : Row R) :
    Close (upper a b c) (middle (total a) (total b) (total c)) := by
  have h := close_add (close_add (close_add (close_cube a)
    (close_rot (close_cube b))) (close_rot (close_rot (close_cube c))))
    (close_neg (res_rot (res_mul (res_mul (res_eval a) (res_eval b)) (res_eval c))))
  have id (x y z : R) :
      addE (triple (x^3,0) (y^3,0) (z^3,0)) (-3*(x*y*z),0) = middle x y z := by
    apply Prod.ext <;> simp only [triple,rot,addE,middle,lower] <;> ring
  rw [← id]
  exact h

theorem close_norm {x y : E R} (h : Close x y) : (9:R) ∣ norm x - norm y := by
  obtain ⟨a,b,h1,h2⟩ := h
  refine ⟨a*(y.1-y.2) + b*(2*y.2-y.1) + 3*a^2 - 9*a*b + 9*b^2, ?_⟩
  simp only [norm,h1,h2]
  ring

private theorem middle_norm (x y z : R) :
    (9:R) ∣ norm (middle x y z) - (Y x y z ^ 2 * P x y z ^ 2 - 3 * Q x y z ^ 3) := by
  refine ⟨(x*y+y*z)*(y*z+z*x)*(z*x+x*y) + x*y*z*(y^3+z^3), ?_⟩
  simp only [middle,P,lower,norm,Y,Q]
  ring

/-- Reduction of the full norm modulo nine, for every choice of nine coefficients. -/
theorem norm_nine (a b c : Row R) :
    (9:R) ∣ norm (upper a b c) -
      (Y (total a) (total b) (total c) ^ 2 * P (total a) (total b) (total c) ^ 2
       - 3 * Q (total a) (total b) (total c) ^ 3) := by
  obtain ⟨r,hr⟩ := close_norm (upper_close a b c)
  obtain ⟨s,hs⟩ := middle_norm (total a) (total b) (total c)
  refine ⟨r+s, ?_⟩
  rw [mul_add,← hr,← hs]
  ring

/-- A function inducing the third-power map modulo three. -/
def FrobeniusLift (f : R → R) : Prop := ∀ x, (3:R) ∣ f x - x^3

theorem norm_three (a b c : Row R) {f : R → R} (hf : FrobeniusLift f) :
    let v := lower (f (total a)) (f (total b)) (f (total c))
    (3:R) ∣ (upper a b c).1 - v.1 ∧ (3:R) ∣ (upper a b c).2 - v.2 := by
  obtain ⟨r,s,h1,h2⟩ := upper_close a b c
  obtain ⟨i,hi⟩ := hf (total a)
  obtain ⟨j,hj⟩ := hf (total b)
  obtain ⟨k,hk⟩ := hf (total c)
  simp only [h1,h2,middle,lower]
  rw [sub_eq_iff_eq_add.mp hi, sub_eq_iff_eq_add.mp hj, sub_eq_iff_eq_add.mp hk]
  exact ⟨⟨r - i + k - total a * total b * total c, by ring⟩,
         ⟨-r + 3*s - j + k, by ring⟩⟩

private theorem combine (u y p q x z : R) (hp : p = y^2 - 3*q)
    (hu : (9:R) ∣ u - (y^2*p^2 - 3*q^3))
    (hx : (3:R) ∣ x - y^3) (hz : (3:R) ∣ z - q^3) :
    (9:R) ∣ u*x^2 - y^2*p^2*(x^2-3*z) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hz
  refine ⟨k*x^2 + (-2*y^4*q+3*y^2*q^2)*z + y^6*s - q^3*(x+y^3)*r, ?_⟩
  rw [sub_eq_iff_eq_add.mp hk, hp, sub_eq_iff_eq_add.mp hr, sub_eq_iff_eq_add.mp hs]
  ring

theorem norm_clean (a b c : Row R) {f : R → R} (hf : FrobeniusLift f) :
    let x := total a
    let y := total b
    let z := total c
    (9:R) ∣ norm (upper a b c) * (f (Y x y z))^2 -
      (Y x y z)^2 * (P x y z)^2 * ((f (Y x y z))^2-3 * f (Q x y z)) :=
  combine _ _ _ _ _ _ (lower_norm _ _ _) (norm_nine a b c) (hf _) (hf _)

/-- The elementary factorization used for the three conjugates above w. -/
theorem three_factors (w x y z : R) (hw : w^2 + w + 1 = 0) :
    (x+y+z)*(x+w*y+w^2*z)*(x+w^2*y+w*z) =
      x^3+y^3+z^3-3*x*y*z := by
  have h : (x+w*y+w^2*z)*(x+w^2*y+w*z) = P x y z := by
    have e : w^2 = -w - 1 := by
      calc
        w^2 = (w^2+w+1)-w-1 := by ring
        _ = _ := by rw [hw]; ring
    rw [e]
    simp only [P,norm,lower]
    calc
      _ = ((x-z)^2-(x-z)*(y-z)+(y-z)^2) - (w^2+w+1)*(y-z)^2 := by ring
      _ = _ := by rw [hw]; ring
  rw [mul_assoc,h]
  simp only [P,norm,lower]
  ring

def value (w : R) (x : E R) : R := x.1+w*x.2

private theorem value_mul (w : R) (x y : E R) (hw : w^2+w+1=0) :
    value w (mul x y) = value w x * value w y := by
  simp only [value,mul]
  calc
    _ = (x.1+w*x.2)*(y.1+w*y.2) - (w^2+w+1)*x.2*y.2 := by ring
    _ = _ := by rw [hw]; ring

private theorem value_rot (w : R) (x : E R) (hw : w^2+w+1=0) :
    value w (rot x) = w * value w x := by
  simp only [value,rot]
  calc
    _ = w * (x.1+w*x.2) - (w^2+w+1)*x.2 := by ring
    _ = _ := by rw [hw]; ring

private theorem value_add (w : R) (x y : E R) :
    value w (addE x y) = value w x + value w y := by
  simp only [value,addE]
  ring

private theorem value_neg (w : R) (x : E R) :
    value w (negThree x) = -3 * value w x := by
  simp only [value,negThree]
  ring

theorem value_row (w : R) (a : Row R) (hw : w^2+w+1=0) :
    value w (eval a) = a.1+w*a.2.1+w^2*a.2.2 := by
  simp only [value,eval]
  calc
    _ = a.1+w*a.2.1+w^2*a.2.2 - (w^2+w+1)*a.2.2 := by ring
    _ = _ := by rw [hw]; ring

theorem value_norm (w : R) (x : E R) (hw : w^2+w+1=0) :
    norm x = value w x * value (w^2) x := by
  have e : w^2 = -w - 1 := by
    calc
      w^2 = (w^2+w+1)-w-1 := by ring
      _ = _ := by rw [hw]; ring
  rw [e]
  simp only [norm,value]
  calc
    _ = (x.1+w*x.2) * (x.1+(-w-1)*x.2) + (w^2+w+1)*x.2^2 := by ring
    _ = _ := by rw [hw]; ring

theorem relative_product (u w : R) (a b c : Row R) (hu : u^3=w) (hw : w^2+w+1=0) :
    let x := value w (eval a)
    let y := u * value w (eval b)
    let z := u^2 * value w (eval c)
    value w (upper a b c) = (x+y+z)*(x+w*y+w^2*z)*(x+w^2*y+w*z) := by
  dsimp only
  rw [three_factors w _ _ _ hw]
  simp only [upper,triple,cube,value_add,value_neg,fun x => value_rot w x hw,
    fun x y => value_mul w x y hw]
  rw [← hu]
  ring

end Legendre.NormBridge
