import Std

/-! Packed binary coefficients are low-bit first. The complete degree-nine
factor certificate uses ordinary carryless multiplication and long division. -/
namespace FoldFactors

def factor : Nat → Nat
  | 0 => 0x203 | 1 => 0x217 | 2 => 0x24b | 3 => 0x265
  | 4 => 0x301 | 5 => 0x3a1 | 6 => 0x349 | _ => 0x299

def multiply : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | k+1,a,b => (if b.testBit 0 then a else 0) ^^^ multiply k (a<<<1) (b>>>1)

def productTo : Nat → Nat
  | 0 => 3
  | j+1 => multiply 10 (productTo j) (factor j)

private def divideSteps (f degree : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => divideSteps f degree k (if x.testBit (k+degree) then x ^^^ (f<<<k) else x)

def testDivisor (p f : Nat) :=
  let degree:= if f<4 then 1 else if f<8 then 2 else if f<16 then 3 else 4
  divideSteps f degree (10-degree) p

def reflected (n x : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat → Nat
    | 0,_,acc => acc
    | k+1,y,acc => loop k (y>>>1) ((acc<<<1)+(y%2))
  loop n x 0

theorem full_factorization : productTo 8 = (1<<<73)+1 := by decide +kernel

theorem paired : ∀ i : Fin 4, reflected 10 (factor i.val)=factor (i.val+4) := by decide +kernel

/-- Every candidate binary monic factor of degree one through four has
positive remainder. A reducible polynomial of degree nine has such a factor. -/
theorem no_short_divisor : ∀ i : Fin 8, ∀ a : Fin 30, testDivisor (factor i.val) (a.val+2) ≠ 0 := by
  decide +kernel

theorem degree_nine_units : ∀ i : Fin 8, 2^9≤factor i.val ∧ factor i.val<2^10 ∧ factor i.val%2=1 := by decide +kernel

theorem distinct : ∀ i j : Fin 8, factor i.val=factor j.val ↔ i=j := by decide +kernel

#print axioms full_factorization
#print axioms no_short_divisor
end FoldFactors
