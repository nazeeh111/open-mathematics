import GridWindows
import OrderTactic

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_westXX : Impossible (westTest X X) := by
  intro r h
  order_certificate h using ".proofs/westXX.ord"

theorem no_westXY : Impossible (westTest X Y) := by
  intro r h
  order_certificate h using ".proofs/westXY.ord"

theorem no_westXZ : Impossible (westTest X Z) := by
  intro r h
  order_certificate h using ".proofs/westXZ.ord"

theorem no_westYX : Impossible (westTest Y X) := by
  intro r h
  order_certificate h using ".proofs/westYX.ord"

theorem no_westYY : Impossible (westTest Y Y) := by
  intro r h
  order_certificate h using ".proofs/westYY.ord"

theorem no_westYZ : Impossible (westTest Y Z) := by
  intro r h
  order_certificate h using ".proofs/westYZ.ord"

theorem no_westZX : Impossible (westTest Z X) := by
  intro r h
  order_certificate h using ".proofs/westZX.ord"

theorem no_westZY : Impossible (westTest Z Y) := by
  intro r h
  order_certificate h using ".proofs/westZY.ord"

theorem no_westZZ : Impossible (westTest Z Z) := by
  intro r h
  order_certificate h using ".proofs/westZZ.ord"

end ThreeRows
