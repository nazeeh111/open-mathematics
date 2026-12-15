import ThresholdData

namespace IrvingLeather.Threshold

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def reported (q c sig : Nat) : Option Nat :=
  mainTrace.findSome? fun (rank, cost, key, score) =>
    if (q, c, sig) = (rank, cost, key) then some score else none

/-- A missing entry lies below the reporting threshold, stored at key zero. -/
def upper (q c sig : Nat) : Option Nat := do
  let low ← reported q c 0
  return (reported q c sig).getD (low-1)

theorem agree : mainTrace = auditTrace ∧
    (mainTrace.map (fun (q,c,s,_) => (q,c,s))).Nodup := by
  decide +kernel

theorem classify :
    tests.length = 63 ∧
    (tests.map (fun (q,c,s,_,_) => (q,c,s))).Nodup ∧
    tests.all (fun (q,c,s,a,b) => s > 0 && upper q c s == some a && a < b) = true := by
  decide +kernel

theorem highest :
    (top.map (fun (_,_,_,_,_,n) => n)).sum = 307200 ∧
    top.all (fun (e,t,u,v,w,_) =>
      e == 1 && t ≤ 28 && u ≤ 114 && v ≤ 100 && w ≤ 25 &&
      (e+t+u+v+w < 268 || w == 25)) = true := by
  decide +kernel

/-- Products of squared norms for isolated and matched vertices.
    The permutation of the four port positions is irrelevant here. -/
theorem degreeBounds :
    ([111,138,190].zip [1,2,3] : List (Nat × Nat)).all (fun (a,j) =>
        a^4 * 25^j ≤ 100^4 * 68^j &&
        (a*294)^4 * 25^(4+j) ≤ 100^8 * 68^(4+j)) = true ∧
    270*25 ≤ 100*68 := by
  decide +kernel

#print axioms agree
#print axioms classify
#print axioms highest
#print axioms degreeBounds

end IrvingLeather.Threshold
