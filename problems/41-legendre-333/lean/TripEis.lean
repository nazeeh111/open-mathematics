import Legendre
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.CharP.Lemmas

/-! Eisenstein coefficients for the sign triples at length 333. -/
namespace Legendre.Trip
open Finset
noncomputable section
set_option maxHeartbeats 1300000

@[ext] structure Eis (K : Type) where
  re : K
  im : K
  deriving DecidableEq

namespace Eis
variable {K : Type} [CommRing K]
instance : Zero (Eis K) := ⟨⟨0,0⟩⟩
instance : One (Eis K) := ⟨⟨1,0⟩⟩
instance : Add (Eis K) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (Eis K) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (Eis K) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (Eis K) :=
  ⟨fun a b => ⟨a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re - a.im*b.im⟩⟩
@[simp] theorem zero_re : (0 : Eis K).re = 0 := rfl
@[simp] theorem zero_im : (0 : Eis K).im = 0 := rfl
@[simp] theorem one_re : (1 : Eis K).re = 1 := rfl
@[simp] theorem one_im : (1 : Eis K).im = 0 := rfl
@[simp] theorem add_re (a b : Eis K) : (a+b).re = a.re+b.re := rfl
@[simp] theorem add_im (a b : Eis K) : (a+b).im = a.im+b.im := rfl
@[simp] theorem neg_re (a : Eis K) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : Eis K) : (-a).im = -a.im := rfl
@[simp] theorem sub_re (a b : Eis K) : (a-b).re = a.re-b.re := rfl
@[simp] theorem sub_im (a b : Eis K) : (a-b).im = a.im-b.im := rfl
@[simp] theorem mul_re (a b : Eis K) : (a*b).re = a.re*b.re - a.im*b.im := rfl
@[simp] theorem mul_im (a b : Eis K) :
    (a*b).im = a.re*b.im + a.im*b.re - a.im*b.im := rfl

instance : CommRing (Eis K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨n,0⟩
  intCast n := ⟨n,0⟩
  add_assoc := by intros; ext <;> simp <;> ring
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp <;> ring
  neg_add_cancel := by intros; ext <;> simp
  sub_eq_add_neg := by intros; ext <;> simp [sub_eq_add_neg]
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring
  mul_assoc := by intros; ext <;> simp <;> ring
  mul_comm := by intros; ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ := by intros; ext <;> simp
  intCast_ofNat := by
    intro n
    change (⟨((n : ℤ) : K),0⟩ : Eis K) = ⟨(n : K),0⟩
    simp
  intCast_negSucc := by
    intro n
    change (⟨(Int.negSucc n : K),0⟩ : Eis K) = - (⟨(n.succ : K),0⟩ : Eis K)
    ext <;> simp

@[simp] theorem nat_re (n : ℕ) : (n : Eis K).re = (n : K) := rfl
@[simp] theorem nat_im (n : ℕ) : (n : Eis K).im = 0 := rfl
@[simp] theorem int_re (n : ℤ) : (n : Eis K).re = (n : K) := rfl
@[simp] theorem int_im (n : ℤ) : (n : Eis K).im = 0 := rfl
@[simp] theorem num_re (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Eis K).re = ofNat(n) := rfl
@[simp] theorem num_im (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Eis K).im = 0 := rfl

def conjugate : Eis K →+* Eis K where
  toFun a := ⟨a.re-a.im,-a.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> ring
  map_mul' := by intros; ext <;> simp <;> ring

@[simp] theorem conj_re (a : Eis K) : (conjugate a).re = a.re-a.im := rfl
@[simp] theorem conj_im (a : Eis K) : (conjugate a).im = -a.im := rfl
@[simp] theorem conj_conj (a : Eis K) : conjugate (conjugate a) = a := by
  ext <;> simp
def rho : Eis K := ⟨0,1⟩
theorem quad : (rho : Eis K)^2 + rho + 1 = 0 := by
  ext <;> simp [rho,pow_two]
theorem cube : (rho : Eis K)^3 = 1 := by
  ext <;> simp [rho,pow_succ]
def normE (a : Eis K) := a.re^2 - a.re*a.im + a.im^2
theorem sq_re (a : Eis K) : (a * conjugate a).re = normE a := by simp [normE]; ring
theorem sq_mul (a b : Eis K) : normE (a*b) = normE a * normE b := by simp [normE]; ring
@[simp] theorem sq_conj (a : Eis K) : normE (conjugate a) = normE a := by simp [normE]; ring
@[simp] theorem sq_neg (a : Eis K) : normE (-a) = normE a := by simp [normE]
theorem four_sq (a : Eis K) : 4*normE a = (2*a.re-a.im)^2+3*a.im^2 := by unfold normE; ring
end Eis

abbrev I := Eis ℤ
open Eis

theorem sq_nn (z : I) : 0 ≤ normE z := by
  nlinarith [four_sq z, sq_nonneg (2*z.re-z.im), sq_nonneg z.im]
theorem sq_eq (z : I) : normE z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h,normE]⟩
  have f := four_sq z
  have hi : z.im=0 := by nlinarith [sq_nonneg (2*z.re-z.im), sq_nonneg z.im]
  have hr : z.re=0 := by rw [hi] at f; nlinarith
  ext <;> simp [hi,hr]

def Alphabet (z : I) := z=0 ∨ normE z = 1
theorem sq_le {z : I} (h : Alphabet z) : normE z ≤ 1 := by
  rcases h with h|h
  · simp [h,normE]
  · exact le_of_eq h

end
end Legendre.Trip
