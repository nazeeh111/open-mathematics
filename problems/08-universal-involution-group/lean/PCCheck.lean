import PCQuery
import PCElimination

/-!
Each proposed equation is the XOR of its own pivot with an arbitrary
selection of strictly higher pivots. Each pivot has a leading one
and arbitrary lower bits. This design permits malformed elimination
data to fail an equality but never to fake full rank.
-/

namespace UniversalInvolutionGroup.PC.Certificate

def remainder (i : Nat) :=
  let code := below i
  ((code >>> 13) <<< (code % 8192)) % 2^i

def pivot (i : Nat) := 2^i ^^^ remainder i

def extra (i : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, code =>
    if code = 0 then 0
    else
      let j := code % 8192
      let tail := extra i fuel (code >>> 13)
      if i < j ∧ j < size then pivot j ^^^ tail else tail

def expected (i : Nat) := pivot i ^^^ extra i 2048 (combination i)

def checkAt (i : Nat) : Bool := answer (query i) == some (expected i)

end UniversalInvolutionGroup.PC.Certificate
