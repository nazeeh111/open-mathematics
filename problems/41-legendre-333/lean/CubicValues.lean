import NormBridge

namespace Legendre.NormBridge

/-! Substitution z ↦ z³ for arbitrary integer coefficients. The expressions
in the nine positions are given by lists in ascending degree in z. -/

variable {R : Type} [CommRing R]

def Subst (x y : R) : Prop := (3:R) ∣ y - x^3

private lemma sub_add {x y u v : R} (h : Subst x y) (k : Subst u v) :
    Subst (x+u) (y+v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a+b-x*u*(x+u),?_⟩
  rw [sub_eq_iff_eq_add.mp ha, sub_eq_iff_eq_add.mp hb]
  ring

private lemma sub_mul {x y u v : R} (h : Subst x y) (k : Subst u v) :
    Subst (x*u) (y*v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a*v+x^3*b,?_⟩
  rw [sub_eq_iff_eq_add.mp ha, sub_eq_iff_eq_add.mp hb]
  ring

private lemma sub_nat (n : ℕ) : Subst (n:R) (n:R) := by
  induction n with
  | zero => simp [Subst]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact sub_add ih (by simp [Subst])

private lemma sub_int (n : ℤ) : Subst (n:R) (n:R) := by
  cases n with
  | ofNat n => simpa using (sub_nat (R:=R) n)
  | negSucc n =>
    rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    obtain ⟨c,h⟩ := sub_nat (R:=R) (n+1)
    rw [Nat.cast_add,Nat.cast_one] at h
    refine ⟨-c,?_⟩
    calc
      _ = -(((n:R)+1) - ((n:R)+1)^3) := by ring
      _ = _ := by rw [h]; ring

def atZ (z : R) : List ℤ → R
  | [] => 0
  | a::p => (a:R) + z * atZ z p

theorem sub_atZ (z : R) (p : List ℤ) : Subst (atZ z p) (atZ (z^3) p) := by
  induction p with
  | nil => simp [Subst,atZ]
  | cons a p ih =>
    exact sub_add (sub_int a) (sub_mul (show Subst z (z^3) by simp [Subst]) ih)

abbrev Coeff := Row (List ℤ)

def atRow (z : R) (a : Coeff) : Row R :=
  (atZ z a.1, atZ z a.2.1, atZ z a.2.2)

def atSum (z : R) (a : Coeff) : R := total (atRow z a)

lemma sub_sum (z : R) (a : Coeff) : Subst (atSum z a) (atSum (z^3) a) :=
  sub_add (sub_add (sub_atZ z a.1) (sub_atZ z a.2.1)) (sub_atZ z a.2.2)

def lowAt (z : R) (a b c : Coeff) : E R :=
  lower (atSum z a) (atSum z b) (atSum z c)

def highAt (z : R) (a b c : Coeff) : E R :=
  upper (atRow z a) (atRow z b) (atRow z c)

def sumAt (z : R) (a b c : Coeff) : R :=
  Y (atSum z a) (atSum z b) (atSum z c)

/-- Both cubic coordinates after substitution. No condition on the
coefficient ring, z or the nine polynomials is necessary. -/
theorem cubic_substitution (z : R) (a b c : Coeff) :
    (3:R) ∣ (highAt z a b c).1 - (lowAt (z^3) a b c).1 ∧
    (3:R) ∣ (highAt z a b c).2 - (lowAt (z^3) a b c).2 := by
  obtain ⟨r,s,h1,h2⟩ := upper_close (atRow z a) (atRow z b) (atRow z c)
  obtain ⟨i,hi⟩ := sub_sum z a
  obtain ⟨j,hj⟩ := sub_sum z b
  obtain ⟨k,hk⟩ := sub_sum z c
  simp only [highAt, lowAt, h1, h2, middle, lower]
  rw [sub_eq_iff_eq_add.mp hi, sub_eq_iff_eq_add.mp hj, sub_eq_iff_eq_add.mp hk]
  simp only [atSum]
  exact ⟨⟨r - i + k - total (atRow z a)*total (atRow z b)*total (atRow z c), by ring⟩,
         ⟨-r + 3*s - j + k, by ring⟩⟩

private lemma sub_clean {x y z x' y' z' u : R}
    (h : Subst x x') (k : Subst y y') (l : Subst z z')
    (hu : (9:R) ∣ u - (Y x y z ^ 2 * P x y z ^ 2 - 3 * Q x y z ^ 3)) :
    (9:R) ∣ u * Y x' y' z' ^ 2 - Y x y z ^ 2 * P x y z ^ 2 * P x' y' z' := by
  have hy : Subst (Y x y z) (Y x' y' z') := sub_add (sub_add h k) l
  have hq : Subst (Q x y z) (Q x' y' z') :=
    sub_add (sub_add (sub_mul h k) (sub_mul k l)) (sub_mul l h)
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hq
  let v := Y x y z
  let q := Q x y z
  refine ⟨a*Y x' y' z'^2 + (-2*v^4*q+3*v^2*q^2)*Q x' y' z' + v^6*c -
    q^3*(Y x' y' z'+v^3)*b,?_⟩
  dsimp only [v,q]
  rw [sub_eq_iff_eq_add.mp ha, lower_norm x' y' z', lower_norm x y z,
    sub_eq_iff_eq_add.mp hb, sub_eq_iff_eq_add.mp hc]
  ring

theorem norm_substitution (z : R) (a b c : Coeff) :
    (9:R) ∣ norm (highAt z a b c) * sumAt (z^3) a b c ^ 2 -
      sumAt z a b c ^ 2 * norm (lowAt z a b c) ^ 2 * norm (lowAt (z^3) a b c) :=
  sub_clean (sub_sum z a) (sub_sum z b) (sub_sum z c)
    (norm_nine (atRow z a) (atRow z b) (atRow z c))

/-- Evaluation at the nine exponents, grouped by their residue modulo three. -/
def nineAt (u z : R) (a b c : Coeff) : R :=
  let g (d : Coeff) := atZ z d.1 + u^3 * atZ z d.2.1 + u^6 * atZ z d.2.2
  g a + u * g b + u^2 * g c

private lemma nine_value (t w z : R) (a b c : Coeff) (ht : t^3=w) (hw : w^2+w+1=0) :
    nineAt t z a b c =
      value w (eval (atRow z a)) + t * value w (eval (atRow z b)) +
      t^2 * value w (eval (atRow z c)) := by
  rw [value_row w _ hw,value_row w _ hw,value_row w _ hw]
  simp only [nineAt,atRow,← ht]
  ring

def productAt (u w z : R) (a b c : Coeff) : R :=
  nineAt u z a b c * nineAt (u*w) z a b c * nineAt (u*w^2) z a b c

private lemma cube_one (w : R) (hw : w^2+w+1=0) : w^3=1 := by
  calc
    _ = (w-1)*(w^2+w+1)+1 := by ring
    _ = _ := by rw [hw];ring

theorem product_value (u w z : R) (a b c : Coeff) (hu : u^3=w) (hw : w^2+w+1=0) :
    value w (highAt z a b c) = productAt u w z a b c := by
  have h := cube_one w hw
  have h1 : (u*w)^3=w := by rw [mul_pow,hu,h,mul_one]
  have h2 : (u*w^2)^3=w := by rw [mul_pow,← pow_mul,show 2*3=3*2 by rfl,pow_mul,hu,h];ring
  unfold highAt productAt
  rw [relative_product u w _ _ _ hu hw,nine_value u w _ _ _ _ hu hw,
    nine_value _ w _ _ _ _ h1 hw,nine_value _ w _ _ _ _ h2 hw]
  have h4 : (u*w^2)^2=u^2*w := by
    rw [mul_pow,← pow_mul,show 2*2=3+1 by rfl,pow_succ w 3,h,one_mul]
  rw [h4]
  congr 2 <;> ring

theorem full_product (u w z : R) (a b c : Coeff) (hu : u^3=w) (hw : w^2+w+1=0) :
    norm (highAt z a b c) = productAt u w z a b c * productAt (u^2) (w^2) z a b c := by
  have hw' : (w^2)^2+w^2+1=0 := by
    calc
      _ = (w^2+w+1)*(w^2-w+1) := by ring
      _ = _ := by rw [hw,zero_mul]
  have hu' : (u^2)^3=w^2 := by rw [← pow_mul,show 2*3=3*2 by rfl,pow_mul,hu]
  rw [value_norm w _ hw,product_value u w _ _ _ _ hu hw,
    product_value (u^2) (w^2) _ _ _ _ hu' hw']

end Legendre.NormBridge
