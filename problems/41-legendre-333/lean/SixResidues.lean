import SixData

namespace Legendre.Six

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem checkLow : low.all (fun t => test t (fun a b => decide (accepts a b))) = true := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem checkHigh : high.all (fun t =>
    test t (fun a b => decide (¬ accepts (-74-a) (-74-b)))) = true := by
  decide

end Legendre.Six
