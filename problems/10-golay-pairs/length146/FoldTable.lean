import Std
import FoldTableData

namespace FoldTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Read one 73-bit limb of the generated native table, in exponent order. -/
def entry (axis i : Nat) : Nat × Nat :=
  ((FoldTableData.direct axis >>> (73*i)) &&& (2^73-1),
   (FoldTableData.inverse axis >>> (73*i)) &&& (2^73-1))

def rot (x k : Nat) : Nat := ((x<<<k) &&& (2^73-1)) ||| (x>>>(73-k))

private def near (x k : Nat) := rot x k ^^^ rot x (73-k)

/-- Multiplication modulo 1+z^73 by a fixed symmetric Laurent polynomial. -/
def step (axis x : Nat) : Nat :=
  match axis with
  | 0 => x ^^^ near x 8 ^^^ near x 10
  | 1 => x ^^^ near x 1 ^^^ near x 30
  | 2 => near x 33 ^^^ near x 35
  | _ => near x 16 ^^^ near x 19

private def recurrence (axis : Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    let p:=entry axis j
    (step axis p.1 == (entry axis ((j+1)%511)).1) &&
    (rot p.2 72 == (entry axis ((511-j)%511)).1) &&
    recurrence axis j

private def remAux (f : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => remAux f n (if x.testBit (n+9) then x ^^^ (f<<<n) else x)

def rem9 (x f : Nat) := remAux f 64 x

private def factor : Nat → Nat
  | 0 => 0x203 | 1 => 0x217 | 2 => 0x24b | 3 => 0x265
  | 4 => 0x301 | 5 => 0x3a1 | 6 => 0x349 | _ => 0x299

private def residueSupport (axis : Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    (rem9 (rot (entry axis 0).1 37) (factor j) ==
        (if axis==j%4 then 1 else 0)) && residueSupport axis j

private def mul9 (f a b : Nat) : Nat := Id.run do
  -- Only degrees below 17 occur before reduction.
  let rec loop : Nat → Nat → Nat → Nat → Nat
    | 0,_,_,v => v
    | k+1,x,y,v => loop k (x<<<1) (y>>>1) (if y.testBit 0 then x ^^^ v else v)
  return remAux f 8 (loop 9 a b 0)

private def orbit9 (f g : Nat) : Nat → Nat → Nat → Bool
  | 0,v,seen => v==1 && seen==2^512-2
  | n+1,v,seen => v != 0 && !(seen.testBit v) && orbit9 f g n (mul9 f g v) (seen ||| (1<<<v))

def checkAxis (i : Nat) : Bool :=
  let f:=factor i
  recurrence i 511 && residueSupport i 8 && orbit9 f (rem9 (step i 1) f) 511 1 0

private def weightParity (x : Nat) : Bool :=
  let x:=x ^^^ (x>>>64)
  let x:=x ^^^ (x>>>32)
  let x:=x ^^^ (x>>>16)
  let x:=x ^^^ (x>>>8)
  let x:=x ^^^ (x>>>4)
  let x:=x ^^^ (x>>>2)
  (x ^^^ (x>>>1)).testBit 0

theorem constant_coordinate : ∀ j : Fin 4, weightParity (entry j.val 0).1=false := by decide +kernel

theorem zero_exponents :
    ((((2^73-1) ^^^ (entry 0 0).1 ^^^ (entry 1 0).1 ^^^ (entry 2 0).1 ^^^ (entry 3 0).1) = 1<<<36) ∧
    ((((2^73-1) ^^^ (entry 0 0).2 ^^^ (entry 1 0).2 ^^^ (entry 2 0).2 ^^^ (entry 3 0).2) = 1<<<37))) := by
  decide +kernel

theorem all_axes : (checkAxis 0 && checkAxis 1 && checkAxis 2 && checkAxis 3)=true := by decide +kernel

#print axioms all_axes
end FoldTable
