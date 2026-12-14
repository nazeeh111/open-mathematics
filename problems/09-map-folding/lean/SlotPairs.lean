import ScaleSlots

/-! All possible restrictions of one lifted slot to at most two passes.
Only pieces with a common shape and a compatible order need testing. -/

namespace ThreeRows.Lift
open Piece

set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

private def Check (p q : Piece) := ∀ i < 2, ∀ j < 2,
  Permitted p q i j → Small p q i j

private instance (p q) : Decidable (Check p q) := by unfold Check; infer_instance

private theorem check_upright_upright : Check upright upright := by decide +kernel
private theorem check_reflected_reflected : Check reflected reflected := by decide +kernel
private theorem check_x_x : Check x x := by decide +kernel
private theorem check_x_y : Check x y := by decide +kernel
private theorem check_x_zx : Check x zx := by decide +kernel
private theorem check_x_zy : Check x zy := by decide +kernel
private theorem check_y_x : Check y x := by decide +kernel
private theorem check_y_y : Check y y := by decide +kernel
private theorem check_y_zx : Check y zx := by decide +kernel
private theorem check_y_zy : Check y zy := by decide +kernel
private theorem check_zx_x : Check zx x := by decide +kernel
private theorem check_zx_y : Check zx y := by decide +kernel
private theorem check_zx_zx : Check zx zx := by decide +kernel
private theorem check_zx_zy : Check zx zy := by decide +kernel
private theorem check_zy_x : Check zy x := by decide +kernel
private theorem check_zy_y : Check zy y := by decide +kernel
private theorem check_zy_zx : Check zy zx := by decide +kernel
private theorem check_zy_zy : Check zy zy := by decide +kernel

theorem checked_pairs : PairChecks := by
  intro p q
  cases p <;> cases q
  · exact check_upright_upright
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · exact check_reflected_reflected
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · exact check_x_x
  · exact check_x_y
  · exact check_x_zx
  · exact check_x_zy
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · exact check_y_x
  · exact check_y_y
  · exact check_y_zx
  · exact check_y_zy
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · exact check_zx_x
  · exact check_zx_y
  · exact check_zx_zx
  · exact check_zx_zy
  · simp [Permitted,shape]
  · simp [Permitted,shape]
  · exact check_zy_x
  · exact check_zy_y
  · exact check_zy_zx
  · exact check_zy_zy

end ThreeRows.Lift
