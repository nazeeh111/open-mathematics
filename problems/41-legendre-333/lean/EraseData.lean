import Nine
import Counts

/-! Three short modular checks for a binary column of length nine. -/
namespace Legendre.Erase
open Finset

def ok (e s t : ℤ) : Prop :=
  ((e%8 = 0 ∨ e%8 = 2) ∧ s%4 = 0 ∧ t%4 = 0) ∨
  ((e%8 = 4 ∨ e%8 = 6) ∧ (s%4 ≠ 0 ∨ t%4 ≠ 0))

instance (e s t : ℤ) : Decidable (ok e s t) := by
  unfold ok
  infer_instance

def readBit (b : Fin 2) : ℤ := b.val

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Fin 2,
    let a0 := readBit b0 - readBit b3
    let a1 := readBit b1 - readBit b4
    let a2 := readBit b2 - readBit b5
    let a3 := readBit b3 - readBit b6
    let a4 := readBit b4 - readBit b7
    let a5 := readBit b5 - readBit b8
    let a6 := readBit b6 - readBit b0
    let a7 := readBit b7 - readBit b1
    let a8 := readBit b8 - readBit b2
    ok (a0*a0 + a1*a1 + a2*a2 + a3*a3 + a4*a4 + a5*a5 + a6*a6 + a7*a7 + a8*a8)
       (a0*a1 + a1*a2 + a2*a3 + a3*a4 + a4*a5 + a5*a6 + a6*a7 + a7*a8 + a8*a0)
       (a0*a4 + a1*a5 + a2*a6 + a3*a7 + a4*a8 + a5*a0 + a6*a1 + a7*a2 + a8*a3) := by decide

theorem central (f : ZMod 9 → Fin 2) :
    let d := fun i => readBit (f i) - readBit (f (i+3))
    ok (corr d 0) (corr d 1) (corr d 4) := by
  intro d
  unfold corr
  rw [Nine.sum9, Nine.sum9, Nine.sum9]
  exact bits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)

theorem combine {a b c x y z : ℤ} (f : ok a b c) (g : ok x y z)
    (u : (a+x)%8=6) (v : (b+y)%4=0) (w : (c+z)%4=0) : False := by
  unfold ok at f g
  omega

end Legendre.Erase
