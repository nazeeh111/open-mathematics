import PCBinary
import PCWeight

/-!
An equality carrying a central discrepancy. We track only the specified
power of the discrepancy, so its sign is immaterial and XOR suffices.
A discrepancy of power zero (iteration count zero) in the trivial
linear target forces literal equality. This special case lets one
use the very same collector for the consistency and upper bound tests.
-/

namespace UniversalInvolutionGroup.PC

variable {A : Type} {G : GroupLaws A} {m : Nat} {L : G.Linear}
local infixr:70 " * " => G.mul

def Adjust (G : GroupLaws A) (m : Nat) (L : G.Linear) (x y : A) (e : Nat) :=
  ∃ z, G.Central z ∧ G.iterateSquare m z = L.φ e ∧ x = G.mul y z

variable {x y a b c : A} {p q : Nat}

theorem Adjust.refl (x : A) : Adjust G m L x x 0 :=
  ⟨G.one,G.center_one,(G.iter_zero _).trans L.zero.symm,(G.mulOne _).symm⟩

theorem Adjust.of_eq (h : x = y) : Adjust G m L x y 0 := h ▸ Adjust.refl x

theorem Adjust.trans (h : Adjust G m L x y p) (k : Adjust G m L y a q) :
    Adjust G m L x a (p ^^^ q) := by
  obtain ⟨u,hu,eu,rfl⟩ := h
  obtain ⟨v,hv,ev,rfl⟩ := k
  refine ⟨v*u, G.center_mul hv hu, ?_, G.assoc _ _ _⟩
  rw [G.iter_mul _ (hv u), eu, ev, Nat.xor_comm, L.add]

theorem Adjust.mul (h : Adjust G m L x y p) (k : Adjust G m L a b q) :
    Adjust G m L (x*a) (y*b) (p ^^^ q) := by
  obtain ⟨u,hu,eu,rfl⟩ := h
  obtain ⟨v,hv,ev,rfl⟩ := k
  refine ⟨u*v, G.center_mul hu hv, ?_, ?_⟩
  · rw [G.iter_mul _ (hu v), eu, ev, L.add]
  · rw [G.assoc,← G.assoc u,show u*b = b*u from hu _,G.assoc,G.assoc]

theorem Adjust.left (h : Adjust G m L x y p) (a : A) :
    Adjust G m L (a*x) (a*y) p := by
  simpa only [Nat.zero_xor] using (Adjust.refl a).mul h

theorem Adjust.right (h : Adjust G m L x y p) (a : A) :
    Adjust G m L (x*a) (y*a) p := by
  simpa only [Nat.xor_zero] using h.mul (Adjust.refl a)

theorem Adjust.square (h : Adjust G m L x y p) :
    Adjust G m L (square G.mul x) (square G.mul y) 0 := by
  simpa only [Nat.xor_self] using h.mul h

theorem Adjust.conj (h : Adjust G m L x y p) (a : A) :
    Adjust G m L (G.conj x a) (G.conj y a) p := (h.right a).left _

theorem Adjust.cancel_left (h : Adjust G m L (x*a) (x*b) p) : Adjust G m L a b p := by
  have hh := h.left (G.inv x)
  rwa [← G.assoc, ← G.assoc, G.invMul, G.oneMul, G.oneMul] at hh

theorem Adjust.symm (h : Adjust G m L x y p) : Adjust G m L y x p := by
  obtain ⟨u,hu,eu,rfl⟩ := h
  refine ⟨G.inv u,G.center_inv hu,?_,?_⟩
  · have l := G.iter_mul m (hu (G.inv u))
    rw [G.mulInv, G.iter_zero, eu] at l
    have k : L.φ p * L.φ p = G.one := by rw [← L.add,Nat.xor_self,L.zero]
    exact (G.inverse_unique l.symm).symm.trans (G.inverse_unique k)
  · rw [G.assoc,G.mulInv,G.mulOne]

theorem Adjust.closed (h : Adjust G m L x x p) : L.φ p = G.one := by
  obtain ⟨z,_,he,hz⟩ := h
  have e := congrArg (G.mul (G.inv x)) hz
  rw [G.invMul, ← G.assoc, G.invMul,G.oneMul] at e
  rw [← he,← e,G.iter_zero]

theorem Adjust.matching (h : Adjust G m L x y p) (k : Adjust G m L x y q) :
    L.φ (p ^^^ q) = G.one := (h.trans k.symm).closed

def trivialLinear (G : GroupLaws A) : G.Linear where
  φ _ := G.one
  zero := rfl
  add _ _ := (G.oneMul _).symm
  central _ := G.center_one

theorem Adjust.exact (h : Adjust G 0 (trivialLinear G) x y p) : x = y := by
  obtain ⟨z,_,hz,e⟩ := h
  have z1 : z = G.one := hz
  rw [e,z1,G.mulOne]

end UniversalInvolutionGroup.PC
