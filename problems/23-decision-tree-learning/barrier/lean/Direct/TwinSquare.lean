import Direct.PilotTrace

/-! The signed difference identifies a monotone operation on two bits when it is nonzero. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

/-- The entries have arguments 00, 01, 10, 11 in that order. -/
structure Square where
  ll : Bool
  lh : Bool
  hl : Bool
  hh : Bool
  deriving DecidableEq

namespace Square

def below (a b : Square) : Prop :=
  a.ll ≤ b.ll ∧ a.lh ≤ b.lh ∧ a.hl ≤ b.hl ∧ a.hh ≤ b.hh

def increasing (a : Square) : Prop :=
  a.ll ≤ a.lh ∧ a.ll ≤ a.hl ∧ a.lh ≤ a.hh ∧ a.hl ≤ a.hh

def delta (a : Square) : ℤ :=
  (a.hh.toNat : ℤ) - a.hl.toNat - a.lh.toNat + a.ll.toNat

def read (a : Square) (x y : Bool) : Bool :=
  if x then (if y then a.hh else a.hl) else (if y then a.lh else a.ll)

def both : Square := ⟨false,false,false,true⟩
def either : Square := ⟨false,true,true,true⟩

/-- In the last two cases the answer needs only one of the inputs. -/
def small (a : Square) : Prop :=
  (a.ll = a.lh ∧ a.hl = a.hh) ∨ (a.ll = a.hl ∧ a.lh = a.hh)

theorem classify (a : Square) : increasing a →
    (a.delta = 1 ∧ a = both) ∨ (a.delta = -1 ∧ a = either) ∨
    (a.delta = 0 ∧ a.small) := by
  cases a with
  | mk w x y z =>
    cases w <;> cases x <;> cases y <;> cases z <;>
      unfold increasing delta both either small <;> decide

theorem reduced {a : Square} (h : a.increasing) (z : a.delta = 0) :
    a.small := by
  rcases classify a h with ⟨r,_⟩ | ⟨r,_⟩ | ⟨_,r⟩
  · omega
  · omega
  exact r

theorem recover {a : Square} (h : a.increasing) (nz : a.delta ≠ 0) :
    a = if a.delta = 1 then both else either := by
  rcases classify a h with ⟨r,t⟩ | ⟨r,t⟩ | ⟨r,_⟩
  · rwa [if_pos r]
  · rwa [if_neg (show a.delta ≠ 1 by omega)]
  exact (nz r).elim

theorem measured {a b : Square} (ha : a.increasing) (hb : b.increasing)
    (sig : a.delta = b.delta) (nz : a.delta ≠ 0) : a = b := by
  calc
    a = if a.delta = 1 then both else either := recover ha nz
    _ = if b.delta = 1 then both else either := by rw [sig]
    _ = b := (recover hb (sig ▸ nz)).symm

theorem antisymm {a b : Square} (ab : a.below b) (ba : b.below a) : a = b := by
  cases a
  cases b
  rw [Square.mk.injEq]
  exact ⟨le_antisymm ab.1 ba.1,le_antisymm ab.2.1 ba.2.1,
    le_antisymm ab.2.2.1 ba.2.2.1,le_antisymm ab.2.2.2 ba.2.2.2⟩

end Square

end Direct.Twin
