import Lean

namespace TolerantSpectrum

/-- For magnitude l+d above penalty l, soft thresholding returns d.
This is the integer-scaled improvement in the penalized squared loss. -/
theorem thresholdGain (l d : Nat) :
    (l+d)*(l+d) = l*l + 2*(l*d) + d*d := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm d l]
  omega

def bit (x i : Nat) := x.testBit i

def matching (x : Nat) : Bool :=
  (bit x 0 && bit x 1) ^^ (bit x 2 && bit x 3)

def completeGraph (x : Nat) : Bool :=
  (bit x 0 && bit x 1) ^^ (bit x 0 && bit x 2) ^^
  (bit x 0 && bit x 3) ^^ (bit x 1 && bit x 2) ^^
  (bit x 1 && bit x 3) ^^ (bit x 2 && bit x 3)

/-- Sum of path depths on a four-bit subcube, minimized over proper
splits. Fuel four suffices; 1000 exceeds the complete-tree cost 64. -/
def cost (label : Nat → Bool) : Nat → List Nat → Nat
  | fuel, xs =>
    if xs.all (fun x => label x == label (xs.headD 0)) then 0 else
    match fuel with
    | 0 => 1000
    | n+1 =>
      ((List.range 4).map (fun i =>
        let left := xs.filter (fun x => !(bit x i))
        let right := xs.filter (fun x => bit x i)
        if left.isEmpty || right.isEmpty then 1000
        else xs.length + cost label n left + cost label n right)).foldl min 1000

example : cost matching 4 (List.range 16) = 48 := by decide
example : cost completeGraph 4 (List.range 16) = 56 := by decide

end TolerantSpectrum

namespace TolerantSpectrum

/-- Exact four-bit comparisons between the YES leaf cost squared and
the squared asymptotic NO growth factor at widths one through four. -/
private def easySquared (w : Nat) : Nat :=
  let q := 2^w
  ((q+q*q)/2)^4

example : easySquared 1 < 2^7 := by decide
example : easySquared 2 < 2^14 := by decide
example : easySquared 3 < 2^21 := by decide
example : 2^28 < easySquared 4 := by decide

end TolerantSpectrum
