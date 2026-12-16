import GridWindows
import OrderTactic

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_eastXX : Impossible (eastTest X X) := by
  intro r h
  order_certificate h using ".proofs/eastXX.ord"

theorem no_eastXY : Impossible (eastTest X Y) := by
  intro r h
  order_certificate h using ".proofs/eastXY.ord"

theorem no_eastXZ : Impossible (eastTest X Z) := by
  intro r h
  order_certificate h using ".proofs/eastXZ.ord"

theorem no_eastYX : Impossible (eastTest Y X) := by
  intro r h
  order_certificate h using ".proofs/eastYX.ord"

theorem no_eastYY : Impossible (eastTest Y Y) := by
  intro r h
  order_certificate h using ".proofs/eastYY.ord"

theorem no_eastYZ : Impossible (eastTest Y Z) := by
  intro r h
  order_certificate h using ".proofs/eastYZ.ord"

theorem no_eastZX : Impossible (eastTest Z X) := by
  intro r h
  order_certificate h using ".proofs/eastZX.ord"

theorem no_eastZY : Impossible (eastTest Z Y) := by
  intro r h
  order_certificate h using ".proofs/eastZY.ord"

theorem no_eastZZ : Impossible (eastTest Z Z) := by
  intro r h
  order_certificate h using ".proofs/eastZZ.ord"

end ThreeRows
