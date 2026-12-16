import GridWindows
import OrderTactic

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_gate2 : Impossible (stampTest 2) := by
  intro r h
  order_certificate h using ".proofs/gate2.ord"

theorem no_gate3 : Impossible (stampTest 3) := by
  intro r h
  order_certificate h using ".proofs/gate3.ord"

theorem no_unique : Impossible uniqueTest := by
  intro r h
  order_certificate h using ".proofs/unique.ord"

theorem no_joint00 : Impossible (jointTest 0 0) := by
  intro r h
  order_certificate h using ".proofs/joint00.ord"

theorem no_joint01 : Impossible (jointTest 0 1) := by
  intro r h
  order_certificate h using ".proofs/joint01.ord"

theorem no_joint11 : Impossible (jointTest 1 1) := by
  intro r h
  order_certificate h using ".proofs/joint11.ord"

theorem no_left : Impossible (endTest false) := by
  intro r h
  order_certificate h using ".proofs/left.ord"

theorem no_right : Impossible (endTest true) := by
  intro r h
  order_certificate h using ".proofs/right.ord"

theorem no_next : Impossible nextTest := by
  intro r h
  order_certificate h using ".proofs/next.ord"

theorem no_prev : Impossible prevTest := by
  intro r h
  order_certificate h using ".proofs/prev.ord"

theorem no_comparison : Impossible comparisonTest := by
  intro r h
  order_certificate h using ".proofs/comparison.ord"

end ThreeRows
