import TripRing

/-! Reduction of the 37-site ring.  No field instance for the residue extension
is needed. Cancellation at 167 is proved by the Eisenstein norm. -/
namespace Legendre.Trip
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

abbrev F := ZMod 167
abbrev B := Eis F
abbrev S := A B

def castE (n : ℕ) : I →+* Eis (ZMod n) where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp
  map_add' := by intros; ext <;> simp

@[simp] theorem castE_re (n : ℕ) (a : I) : (castE n a).re = (a.re : ZMod n) := rfl
@[simp] theorem castE_im (n : ℕ) (a : I) : (castE n a).im = (a.im : ZMod n) := rfl
@[simp] theorem cast_conj (n : ℕ) (a : I) :
    castE n (conjugate a) = conjugate (castE n a) := by ext <;> simp

def reduce (n : ℕ) : R →+* A (Eis (ZMod n)) where
  toFun z := encode (fun i => castE n (z i))
  map_zero' := by ext i : 1; simp
  map_one' := by ext i : 1; simp
  map_mul' := by
    intro a b
    ext i : 1
    rw [times,encode_apply,times,map_sum]
    simp
  map_add' := by intros; ext i : 1; simp [coeff_add]

@[simp] theorem reduce_apply (n : ℕ) (a : R) (i : C) :
    reduce n a i = castE n (a i) := encode_apply _ _
@[simp] theorem reduce_adj (n : ℕ) (a : R) :
    reduce n (adj a) = adj (reduce n a) := by ext i : 1; simp

theorem castE_zero (n : ℕ) (z : I) :
    castE n z = 0 ↔ ∃ u : I, z = n*u := by
  constructor
  · intro h
    have r : (n:ℤ) ∣ z.re := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using congrArg Eis.re h
    have i : (n:ℤ) ∣ z.im := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using congrArg Eis.im h
    obtain ⟨a,ha⟩ := r
    obtain ⟨b,hb⟩ := i
    exact ⟨⟨a,b⟩, Eis.ext (by simp [ha]) (by simp [hb])⟩
  · rintro ⟨u,rfl⟩
    ext <;> simp

theorem reduce_zero (n : ℕ) (z : R) :
    reduce n z = 0 ↔ ∃ u : R, z = n*u := by
  constructor
  · intro h
    have v (i : C) : ∃ u : I, z i = n*u := by
      apply (castE_zero n _).mp
      simpa using congrArg (fun f : A (Eis (ZMod n)) => f i) h
    choose u hu using v
    refine ⟨encode u, ?_⟩
    ext i : 1
    rw [coeff_smul,encode_apply,hu]
  · rintro ⟨u,rfl⟩
    ext i : 1
    rw [reduce_apply,coeff_smul,coeff_zero]
    exact (castE_zero n _).mpr ⟨_,rfl⟩

private theorem p167 : Nat.Prime 167 := by decide
local instance : Fact (Nat.Prime 167) := ⟨p167⟩
local instance : CharP B 167 where
  cast_eq_zero_iff n := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
    constructor
    · exact fun h => congrArg Eis.re h
    · exact fun h => Eis.ext h rfl
local instance : ExpChar B 167 := ExpChar.prime p167
local instance : CharP S 167 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : B) = 0 ↔ _
    rw [Finsupp.single_eq_zero, CharP.cast_eq_zero_iff B 167]
local instance : ExpChar S 167 := ExpChar.prime p167

theorem unitMod {p : ℕ} (hp : Nat.Prime p) (x : ZMod p) (hx : x ≠ 0) : IsUnit x := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have u : IsUnit (x.val : ZMod p) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd hp]
    intro t
    have vv := (ZMod.natCast_zmod_eq_zero_iff_dvd x.val p).mpr t
    exact hx (by simpa using vv)
  simpa using u

theorem nr167 {z : B} (h : normE z = 0) : z = 0 := by
  have h₀ : z.im = 0 := by
    by_contra he
    obtain ⟨u,hu⟩ := unitMod p167 z.im he
    have v : ∀ a : F, a^2 - a + 1 ≠ 0 := by decide
    apply v (z.re * (↑(u⁻¹) : F))
    have p : z.im * (↑(u⁻¹) : F) = 1 := by rw [← hu]; simp
    unfold normE at h
    calc
      _ = (z.re * (↑(u⁻¹) : F))^2 - (z.re * (↑(u⁻¹) : F))*(z.im * (↑(u⁻¹) : F))
          + (z.im * (↑(u⁻¹) : F))^2 := by rw [p]; ring
      _ = (z.re^2-z.re*z.im+z.im^2)*(↑(u⁻¹) : F)^2 := by ring
      _ = 0 := by rw [h,zero_mul]
  have h₁ : z.re = 0 := by
    by_contra ne
    exact ((unitMod p167 z.re ne).mul (unitMod p167 z.re ne)).ne_zero (by simpa [normE,h₀,pow_two] using h)
  exact Eis.ext h₁ h₀

theorem cancel167 {z v : B} (h : z ≠ 0) (a : z*v = 0) : v=0 := by
  have b := congrArg normE a
  rw [sq_mul] at b
  apply nr167
  apply (unitMod p167 _ (mt nr167 h)).mul_right_cancel
  simpa [normE,mul_comm] using b

theorem frob167 (a : I) : castE 167 a ^ (167:ℕ) = castE 167 (conjugate a) := by
  have h : a = (a.re:I) + (a.im:I)*rho := by ext <;> simp [rho]
  have q : (rho : B)^167 = conjugate rho := by
    change (rho : B)^(3*55+2) = _
    rw [pow_add, pow_mul, cube, one_pow, one_mul]
    ext <;> simp [pow_two,rho]
  nth_rw 1 [h]
  rw [map_add,map_mul,map_intCast,map_intCast,show castE 167 rho = rho by ext <;> simp [rho]]
  change frobenius B 167 ((a.re:B)+(a.im:B)*rho) = _
  rw [map_add,map_mul,map_intCast,map_intCast]
  change (a.re:B) + (a.im:B) * (rho : B)^167 = _
  rw [q]
  ext <;> simp [rho,sub_eq_add_neg]

end
end Legendre.Trip
