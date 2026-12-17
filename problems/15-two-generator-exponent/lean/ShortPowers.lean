import Counterexample

/-!
A direct formula for the eighth power over every translation. It explains
the choice of low scalar bits and distinguishes the two nonzero determinant
classes on which all lifts have order sixteen.
-/

namespace Kourovka2049
open AffineRank AffineVoltage PlaneReduction
open BitColumns (bit4 digit)
open BitColumns.Printed (printedDigit)

noncomputable section

/-- The binary linear functional with values 1 at 1 and at ω. -/
def ell (a : F4) : Bool := a.getLsbD 0 ^^ a.getLsbD 1

theorem ell_table : ∀ a : F4, ell a = true ↔ a = 1 ∨ a = 2 := by decide +kernel

private theorem ell_sum : ∀ a b : F4,
    bit4 (ell (a ^^^ b)) = bit4 (ell a) + bit4 (ell b) := by decide +kernel

private theorem ell_matrix : ∀ a : Matrix,
    ell (a00 a) = (a.getLsbD 0 ^^ a.getLsbD 1) := by decide +kernel

private theorem double_digit : ∀ u v, 2 * digit u v = bit4 u := by decide

private theorem cancel_bit : ∀ x, bit4 x + bit4 x = 0 := by decide

private theorem low_coeff (g : Q) (j : Fin 3) :
    2 * c g j = if j.val = 0 then
      bit4 (ell (a00 (mm (adj (sl g)) (tr g)))) else 0 := by
  unfold c printedDigit
  rw [double_digit,ell_matrix]
  split <;> rfl

private def pairing (a r : Matrix) := bit4 (ell (a00 (mm (adj a) r)))

private theorem add_first (a h r : Matrix) :
    pairing (a ^^^ h) r = pairing a r + pairing h r := by
  unfold pairing
  have e : a00 (mm (adj (a ^^^ h)) r) =
      a00 (mm (adj a) r) ^^^ a00 (mm (adj h) r) := by
    simp only [mm,act,p00,x0_c,adj,p01,p10,p11]
    simp only [a11,a01,xor_get,add_fm]
    ac_rfl
  rw [e,ell_sum]

private theorem add_second (a r z : Matrix) :
    pairing a (r ^^^ z) = pairing a r + pairing a z := by
  unfold pairing
  rw [mm_xor]
  simp only [a00,xor_get,ell_sum]

private theorem diagonal (r : Matrix) : pairing r r = bit4 (ell (det r)) := by
  have e : a00 (mm (adj r) r) = det r := by
    simp only [mm,act,p00,x0_c,x1_c,adj,p01,det]
    rw [fm_comm (a11 r) (a00 r)]
  rw [pairing,e]

def translationPotential (q g : Q) := pairing (tr g) (tr q)

theorem cost_translation (q g : Q) (hq : sl q = oneMat) (j : Fin 3) :
    linearCost c q g j = translationPotential q (g * letter j) - translationPotential q g := by
  have two := sl_one_square q hq
  rw [linearCost,two,one_mul,one_mul,←two_mul,mul_add,low_coeff,low_coeff,
    sl_mul,tr_mul,hq,one_mm,one_mm]
  unfold translationPotential
  rw [tr_mul]
  by_cases h : j.val = 0
  · rw [if_pos h,if_pos h,show tr (letter j) = oneMat by simp [letter,h]; rfl,mm_one]
    change pairing (sl g) (tr g) + pairing (sl g) (tr q ^^^ tr g) =
      pairing (tr g ^^^ sl g) (tr q) - pairing (tr g) (tr q)
    rw [add_first,add_second,add_left_comm,show
      pairing (sl g) (tr g) + pairing (sl g) (tr g) = 0 from cancel_bit _]
    abel
  · have e : tr (letter j) = 0 := by
      unfold letter
      rw [if_neg h]
      split <;> rfl
    rw [if_neg h,if_neg h,e,mm_zero]
    simp

private theorem weight_translation (q : Q) (hq : sl q = oneMat) (g : Q) (x : W b)
    (hx : x ∈ generated c b) :
    weight x q g = translationPotential q (g*x.base) - translationPotential q g := by
  let P (y : W b) := weight y q g =
    translationPotential q (g*y.base) - translationPotential q g
  have step (y : W b) (hy : P y) (j : Fin 3) : P (y * generator c b j) := by
    unfold P at hy ⊢
    rw [weight_mul,hy,cost_translation q _ hq,Bundle.base_mul,← mul_assoc g]
    change _ = translationPotential q (g*y.base*letter j) - _
    abel
  change P x
  apply Subgroup.closure_induction_right (s := Set.range (generator c b))
    (p := fun y _ => P y) _ _ _ hx
  · unfold P
    rw [Bundle.base_one,mul_one,sub_self]
    change (low 0 + low 0) + (low 0 + low 0) = 0
    decide
  · rintro y _ z ⟨j,rfl⟩ hy
    exact step y hy j
  · rintro y _ z ⟨j,rfl⟩ hy
    let z := generator c b j
    have powers (n : ℕ) : P (y*z^n) := by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ,←mul_assoc]
        exact step _ ih j
    have hi : z^(orderOf z-1) = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos z),pow_orderOf_eq_one]
    exact hi ▸ powers (orderOf z-1)

theorem eighth_translation (x : E) (hx : sl (π x) = oneMat) (g : Q) :
    (x.val^8).fiber g = (⟨0,twice (bit4 (ell (det (tr (π x)))))⟩ : T b) := by
  let q := g * π x * g⁻¹
  have hq : sl q = oneMat := by
    unfold q
    rw [sl_mul,sl_mul,hx,mm_one,←sl_mul,mul_inv_cancel,sl_one]
  have eq : g*x.val.base = q*g := by
    change g * π x = _
    simp [q,mul_assoc]
  have trq : tr q = mm (sl g) (tr (π x)) := by
    have inv : tr g ^^^ mm (sl g) (tr g⁻¹) = 0 := by
      rw [←tr_mul,mul_inv_cancel,tr_one]
    unfold q
    rw [tr_mul,tr_mul,sl_mul,hx,mm_one,BitVec.xor_comm (tr g),BitVec.xor_assoc,inv]
    simp
  have detq : det (tr q) = det (tr (π x)) := by rw [trq,determinant_mul,det_sl,u_fm]
  have p0 : parity x.val q g = 0 := by
    rw [parity,sl_one_square q hq,one_mul,one_mul]
    funext i
    exact (by decide : ∀ z : ZMod 2, z+z=0)
      ((x.val.fiber g).bits i + (x.val.fiber (q*g)).bits i)
  have weight_eq : weight x.val q g = bit4 (ell (det (tr (π x)))) := by
    rw [weight_translation q hq g _ x.property,eq,translationPotential,translationPotential,
      tr_mul,hq,one_mm,add_first,diagonal,detq,add_sub_cancel_right]
  have h4 : (x.val^4).base = 1 := by
    rw [Bundle.base_pow,show (4 : ℕ) = 2*2 by decide,pow_mul]
    change ((π x)^2)^2 = 1
    rw [sl_one_square _ hx,one_pow]
  rw [show (8 : ℕ) = 4*2 by decide,pow_mul,Bundle.fiber_pow _ h4,
    fourth_square _ _ _ eq,p0,weight_eq,map_zero,
    show pairCost 0 = 0 by rfl,add_zero]

theorem order_sixteen_iff (x : E) :
    orderOf x = 16 ↔ sl (π x) = oneMat ∧ (det (tr (π x)) = 1 ∨ det (tr (π x)) = 2) := by
  rw [←ell_table]
  constructor
  · intro h
    have hg : good (π x) := by
      by_contra bad
      have d := orderOf_map_dvd π x
      rw [h] at d
      have q4 : (π x)^4 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp
          (Nat.dvd_gcd d (orderOf_dvd_of_pow_eq_one (pow_sixty _)))
      have dd := orderOf_dvd_of_pow_eq_one (kill_bad x ⟨q4,bad⟩)
      rw [h] at dd
      exact (by decide : ¬16 ∣ 8) dd
    refine ⟨hg.1,?_⟩
    by_contra! nz
    have he : x^8 = 1 := by
      apply Subtype.ext
      change x.val^8 = 1
      apply Bundle.ext
      · rw [Bundle.base_pow,show (8 : ℕ)=2*4 by decide,pow_mul]
        change ((π x)^2)^4 = 1
        rw [sl_one_square _ hg.1,one_pow]
      · funext g
        rw [eighth_translation x hg.1]
        cases he : ell (det (tr (π x))) with
        | true => exact False.elim (nz he)
        | false => rfl
    have dd := orderOf_dvd_of_pow_eq_one he
    rw [h] at dd
    exact (by decide : ¬16 ∣ 8) dd
  · rintro ⟨hq,he⟩
    have hg : good (π x) := by
      refine ⟨hq,?_⟩
      intro zero
      rw [zero] at he
      contradiction
    change orderOf x = 2^(3+1)
    apply orderOf_eq_prime_pow _ (good_bound x hg)
    intro zero
    have t := eighth_translation x hq 1
    rw [he] at t
    have h : x.val^8 = 1 := congrArg Subtype.val zero
    rw [h] at t
    exact (by decide : (0 : ZMod 8) ≠ 4) (congrArg Label.scalar t)

#print axioms eighth_translation
#print axioms order_sixteen_iff

end
end Kourovka2049
