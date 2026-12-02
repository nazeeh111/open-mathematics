import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.Ring

/-! The finite tensor group used for the exponent-eight kernel construction.
The second coordinate retains *ordered* pairs, so the multiplication cocycle
need not be symmetric. -/

namespace FiniteTensorGroup

noncomputable section
universe u v

@[ext] structure Carrier (E : Type u) where
  linear : E → ZMod 8
  tensor : E × E → ZMod 2

def parity : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) _

private def product {E : Type u} (x y : Carrier E) : Carrier E :=
  ⟨fun i => x.linear i + y.linear i,
   fun ij => x.tensor ij + y.tensor ij + parity (x.linear ij.1) * parity (y.linear ij.2)⟩

private def inverse {E : Type u} (x : Carrier E) : Carrier E :=
  ⟨fun i => -x.linear i,
   fun ij => -x.tensor ij + parity (x.linear ij.1) * parity (x.linear ij.2)⟩

instance {E : Type u} : Group (Carrier E) where
  one := ⟨fun _ => 0, fun _ => 0⟩
  mul := product
  inv := inverse
  mul_assoc x y z := by
    apply Carrier.ext <;> funext i
    · exact add_assoc _ _ _
    · change (x.tensor i + y.tensor i + parity (x.linear i.1) * parity (y.linear i.2)) +
          z.tensor i + parity (x.linear i.1 + y.linear i.1) * parity (z.linear i.2) =
        x.tensor i + (y.tensor i + z.tensor i + parity (y.linear i.1) * parity (z.linear i.2)) +
          parity (x.linear i.1) * parity (y.linear i.2 + z.linear i.2)
      rw [map_add, map_add]
      ring
  one_mul x := by
    apply Carrier.ext <;> funext i
    · exact zero_add _
    · change 0 + x.tensor i + parity 0 * parity (x.linear i.2) = x.tensor i
      simp
  mul_one x := by
    apply Carrier.ext <;> funext i
    · exact add_zero _
    · change x.tensor i + 0 + parity (x.linear i.1) * parity 0 = x.tensor i
      simp
  inv_mul_cancel x := by
    apply Carrier.ext <;> funext i
    · change -x.linear i + x.linear i = 0
      simp
    · change (-x.tensor i + _ * _) + x.tensor i + parity (-x.linear i.1) * _ = 0
      rw [map_neg]
      ring

@[simp] theorem one_linear {E : Type u} (i : E) : (1 : Carrier E).linear i = 0 := rfl
@[simp] theorem one_tensor {E : Type u} (ij : E × E) : (1 : Carrier E).tensor ij = 0 := rfl

@[simp] theorem mul_linear {E : Type u} (x y : Carrier E) (i : E) :
    (x*y).linear i = x.linear i + y.linear i := rfl

theorem mul_tensor {E : Type u} (x y : Carrier E) (ij : E × E) :
    (x*y).tensor ij = x.tensor ij + y.tensor ij + parity (x.linear ij.1) * parity (y.linear ij.2) := rfl

theorem linear_pow {E : Type u} (x : Carrier E) (n : ℕ) (i : E) :
    (x^n).linear i = (n : ZMod 8) * x.linear i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_linear, ih, Nat.cast_succ, add_mul, one_mul]

private theorem double_mod_two (a : ZMod 2) : a+a=0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem square {E : Type u} (x : Carrier E) :
    x^2 = ⟨fun i => 2 * x.linear i,
      fun ij => parity (x.linear ij.1) * parity (x.linear ij.2)⟩ := by
  rw [pow_two]
  apply Carrier.ext <;> funext i
  · exact (two_mul _).symm
  · rw [mul_tensor, double_mod_two, zero_add]

theorem pow_eight {E : Type u} (x : Carrier E) : x^8=1 := by
  apply Carrier.ext <;> funext i
  · rw [linear_pow, show ((8 : ℕ) : ZMod 8)=0 by decide, zero_mul, one_linear]
  · rw [show (8 : ℕ)=4*2 by decide, pow_mul, square]
    change parity ((x^4).linear i.1) * parity ((x^4).linear i.2) = 0
    simp only [linear_pow, map_mul, map_natCast, show ((4 : ℕ) : ZMod 2)=0 by decide, zero_mul]

theorem exponent_eq_eight {E : Type u} [Nonempty E] : Monoid.exponent (Carrier E) = 8 := by
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr pow_eight
  · let x : Carrier E := ⟨fun _ => 1, fun _ => 0⟩
    let i : E := Classical.choice inferInstance
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ 8).mp
    have eq := congrArg (fun (y : Carrier E) => y.linear i) (Monoid.pow_exponent_eq_one x)
    simpa [linear_pow,x] using eq

instance {E : Type u} [Finite E] : Finite (Carrier E) :=
  Finite.of_injective (fun x : Carrier E => (x.linear,x.tensor)) (by
    intro x y h
    exact Carrier.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def evenPart (E : Type u) : Subgroup (Carrier E) where
  carrier := {x | ∀ i, parity (x.linear i)=0}
  one_mem' i := by simp
  mul_mem' hx hy i := by rw [mul_linear,map_add,hx,hy,add_zero]
  inv_mem' hx i := by change parity (-_)=0; rw [map_neg,hx,neg_zero]

theorem even_central {E : Type u} {x : Carrier E} (hx : x ∈ evenPart E) (y : Carrier E) :
    Commute x y := by
  change ∀ i, parity (x.linear i)=0 at hx
  change x*y=y*x
  apply Carrier.ext <;> funext i
  · exact add_comm _ _
  · simp [mul_tensor,hx,add_comm]

theorem commutator_mem_even {E : Type u} (x y : Carrier E) :
    x*y*x⁻¹*y⁻¹ ∈ evenPart E := by
  intro i
  change parity (x.linear i + y.linear i + -x.linear i + -y.linear i) = 0
  have h : x.linear i + y.linear i + -x.linear i + -y.linear i = 0 := by ring
  rw [h,map_zero]

theorem commutator_central {E : Type u} (x y z : Carrier E) :
    Commute (x*y*x⁻¹*y⁻¹) z := even_central (commutator_mem_even x y) z

/-- Relabel both tensor indices by the same bijection. -/
def relabel {E : Type u} {F : Type v} (f : E ≃ F) : Carrier E ≃* Carrier F where
  toFun x := ⟨fun i => x.linear (f.symm i), fun ij => x.tensor (f.symm ij.1,f.symm ij.2)⟩
  invFun x := ⟨fun i => x.linear (f i), fun ij => x.tensor (f ij.1,f ij.2)⟩
  left_inv x := by ext i <;> simp
  right_inv x := by ext i <;> simp
  map_mul' _ _ := rfl

def permutationAction (E : Type u) : Equiv.Perm E →* MulAut (Carrier E) where
  toFun := relabel
  map_one' := DFunLike.ext _ _ fun _ => rfl
  map_mul' _ _ := DFunLike.ext _ _ fun _ => rfl

/-- Divide an even coordinate by two, taking the result modulo four. -/
def half (a : ZMod 8) : ZMod 4 := (a.val / 2 : ℕ)

def modFour : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) _

/-- The additive injection from the binary field to the even residues. -/
def twiceBit (b : ZMod 2) : ZMod 4 := 2 * (b.val : ZMod 4)

private theorem half_add : ∀ a b : ZMod 8, parity a = 0 → parity b = 0 →
    half (a+b) = half a + half b := by decide

private theorem half_double : ∀ a : ZMod 8, half (2*a) = modFour a := by decide

private theorem twiceBit_add : ∀ a b : ZMod 2,
    twiceBit (a+b) = twiceBit a + twiceBit b := by decide

theorem square_mem_even {E : Type u} (x : Carrier E) : x^2 ∈ evenPart E := by
  intro i
  rw [square]
  change parity (2 * x.linear i) = 0
  rw [map_mul, show parity 2=0 by decide, zero_mul]

open scoped BigOperators

/-- The pair coefficient can be supported on just one orientation of each
unordered edge pair. The definition also permits arbitrary ordered support. -/
def value {E : Type u} [Fintype E] (c : E → ZMod 4) (b : E × E → ZMod 2)
    (x : Carrier E) : ZMod 4 :=
  (∑ i, c i * half (x.linear i)) + ∑ p, twiceBit (b p * x.tensor p)

theorem value_mul {E : Type u} [Fintype E] (c : E → ZMod 4) (b : E × E → ZMod 2)
    {x y : Carrier E} (hx : x ∈ evenPart E) (hy : y ∈ evenPart E) :
    value c b (x*y) = value c b x + value c b y := by
  have hl (i : E) : half ((x*y).linear i) = half (x.linear i) + half (y.linear i) :=
    half_add _ _ (hx i) (hy i)
  have ht (p : E × E) : (x*y).tensor p = x.tensor p + y.tensor p := by
    rw [mul_tensor, hx p.1, zero_mul, add_zero]
  simp only [value,hl,ht,mul_add,twiceBit_add,Finset.sum_add_distrib]
  ring

theorem value_one {E : Type u} [Fintype E] (c : E → ZMod 4) (b : E × E → ZMod 2) :
    value c b 1 = 0 := by
  simp [value, show half 0=0 by decide, show twiceBit 0=0 by decide]

def evenCharacter {E : Type u} [Fintype E] (c : E → ZMod 4) (b : E × E → ZMod 2) :
    evenPart E →* Multiplicative (ZMod 4) where
  toFun x := Multiplicative.ofAdd (value c b x.val)
  map_one' := congrArg Multiplicative.ofAdd (value_one c b)
  map_mul' x y := congrArg Multiplicative.ofAdd (value_mul c b x.property y.property)

theorem character_on_square {E : Type u} [Fintype E] (c : E → ZMod 4)
    (b : E × E → ZMod 2) (x : Carrier E) :
    (evenCharacter c b ⟨x^2, square_mem_even x⟩).toAdd =
      (∑ i, c i * modFour (x.linear i)) +
      ∑ p, twiceBit (b p * (parity (x.linear p.1) * parity (x.linear p.2))) := by
  change value c b (x^2) = _
  rw [square]
  simp only [value,half_double]

#print axioms evenCharacter
#print axioms character_on_square
#print axioms permutationAction
#print axioms exponent_eq_eight
#print axioms even_central
#print axioms relabel

end
end FiniteTensorGroup
