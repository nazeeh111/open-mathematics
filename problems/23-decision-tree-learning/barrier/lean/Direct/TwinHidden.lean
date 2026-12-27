import Direct.TwinSquare

/-! A hidden large input is revealed by an oriented pair of partners. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

namespace Square

variable {a b : Square}

theorem dormant (ua : a.increasing) (ub : b.increasing) (ordered : a.below b)
    (diff : a ≠ b) (lo : a.ll = b.ll) (hi : a.hh = b.hh) :
    a.ll = false ∧ b.ll = false ∧ a.hh = true ∧ b.hh = true ∧
    ((a.hl = false ∧ b.hl = true) ∨ (a.lh = false ∧ b.lh = true)) := by
  have bit : a.hl ≠ b.hl ∨ a.lh ≠ b.lh := by
    by_contra! p
    apply diff
    cases a
    cases b
    rw [Square.mk.injEq]
    exact ⟨lo,p.2,p.1,hi⟩
  have jump : ∀ x y : Bool, x ≤ y → x ≠ y → x = false ∧ y = true := by
    decide
  have run : (a.hl = false ∧ b.hl = true) ∨ (a.lh = false ∧ b.lh = true) :=
    bit.imp (jump _ _ ordered.2.2.1) (jump _ _ ordered.2.1)
  have bot : a.ll = false := by
    rcases run with s | s
    · exact le_antisymm (s.1 ▸ ua.2.1) (Bool.false_le _)
    exact le_antisymm (s.1 ▸ ua.1) (Bool.false_le _)
  have top : b.hh = true := by
    rcases run with s | s
    · exact le_antisymm (Bool.le_true _) (s.2 ▸ ub.2.2.2)
    exact le_antisymm (Bool.le_true _) (s.2 ▸ ub.2.2.1)
  exact ⟨bot,lo.symm.trans bot,hi.trans top,top,run⟩

end Square

end Direct.Twin
