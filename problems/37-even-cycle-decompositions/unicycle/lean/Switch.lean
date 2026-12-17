import Flags

/-!
Finite layer calculations with the four states of a travelling edge.
The first bit selects its layer. The second is the required bit in
that layer at the vertex at which the edge arrives.
-/
namespace Branches

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def plus (s t : Q) : Q := mk (low s ^^ low t) (high s ^^ high t)

theorem plusAssoc : ∀ i j k, plus (plus i j) k = plus i (plus j k) := by decide +kernel
theorem zeroPlus : ∀ i, plus i 0 = i := by decide +kernel

def Port (a b : Q) (i j : Q) : Prop := ((port a b).row i).testBit j.val = true
instance decPort (a b i j : Q) : Decidable (Port a b i j) := by unfold Port; infer_instance

theorem usePort {t : Pair} {a b i j : Q} (l : Available t.1 a) (r : Available t.2 b)
    (h : Port a b i j) : Realized t i j := by
  obtain ⟨k,u,p,e,v,w,f,g⟩ := atPort (.tip a,.tip b) i j h
  change read a k = read p k at f
  change read b u = read p u at g
  refine ⟨k,u,p,e,v,w,?_,?_⟩
  · rw [← f]; exact l k
  · rw [← g]; exact r u

/-- One marked position can be combined with a second for
arbitrary translations on the two intervening arcs. -/
def Together (a b c d : Q) : Prop :=
  (parity a ≠ parity b ∧ (parity c ≠ parity d ∨ c = d)) ∨
  (a = b ∧ (parity c ≠ parity d ∨ (c = d ∧ parity a ≠ parity c)))

instance decTogether (a b c d : Q) : Decidable (Together a b c d) := by
  unfold Together
  infer_instance

theorem twoPorts : ∀ a b c d : Q, Together a b c d →
    ∀ x y : Q, ∃ i j : Q, Port a b i j ∧ Port c d (plus j x) (plus i y) := by
  decide +kernel

/-- Normal action at a nonsplit position. -/
def plain (a b : Q) : Q := if a = b then 2 else mk true (parity a)

theorem carry : ∀ a b : Q, parity a = parity b →
    ∀ i, Port a b i (plus i (plain a b)) := by decide +kernel

/-- Effect required of one position for closure. The two
bits of the translation describe layer and bit changes. -/
def Cost (u : Bool) (x : Q) : Bool := high x ^^ (low x && u)

theorem costPlus : ∀ (u : Bool) (x y : Q),
    Cost u (plus x y) = (Cost u x ^^ Cost u y) := by decide +kernel

theorem costZero : ∀ u : Bool, Cost u 0 = false := by decide +kernel

theorem closeEqual : ∀ a x : Q, Cost (parity a) x = true →
    ∃ i j : Q, Port a a i j ∧ plus j x = i := by decide +kernel

theorem closeSplit : ∀ a b x : Q, parity a ≠ parity b →
    low x = false → high x = true →
    ∃ i j : Q, Port a b i j ∧ plus j x = i := by decide +kernel

theorem undoPlus : ∀ i y, plus (plus i y) y = i := by decide +kernel

theorem charge : ∀ a b c d : Q, (a = b ∨ parity a ≠ parity b) →
    parity c = parity d → ¬ Together a b c d →
    Cost (parity a) (plain c d) =
      (((c == d) ^^ parity c) ^^ parity a) ∧
    (parity a ≠ parity b → low (plain c d) = true) := by
  decide +kernel

end Branches
