import Automaton
set_option maxRecDepth 1500
set_option maxHeartbeats 1500000

namespace StateAvoidance.Counterexample

/-- The only positions of an outer anchor that can read the exceptional tape. -/
def InWindow (k i : Nat) : Prop := 9216 ≤ k % 10240 + i ∧ k % 10240 + i < 9728

theorem gateMiss (k i : Nat) (hi : i < 512) (hm : ¬InWindow k i) :
    block k (outerAt i) = outerAt ((i+k)%512) := by
  have hi' : i % 10240 = i := Nat.mod_eq_of_lt (by omega)
  simp only [block, outerAt, clockBy, phase, registerSize, hi', gate, gatePhase, tapeWidth]
  unfold InWindow at hm
  split
  · rename_i h
    omega
  · congr 2 <;> omega

theorem gateHitLow (k i : Nat) (hi : i < 512) (hm : InWindow k i)
    (bit : (i+k)%16 < 8) :
    block k (outerAt i) = .q := by
  have hi' : i % 10240 = i := Nat.mod_eq_of_lt (by omega)
  simp only [block, outerAt, clockBy, phase, registerSize, hi', gate, gatePhase, tapeWidth]
  unfold InWindow at hm
  split
  · split <;> first | rfl | omega
  · omega

theorem gateHitHigh (k i : Nat) (hi : i < 512) (hm : InWindow k i)
    (bit : 8 ≤ (i+k)%16) :
    block k (outerAt i) = outerAt ((2*(i+k))%512) := by
  have hi' : i % 10240 = i := Nat.mod_eq_of_lt (by omega)
  simp only [block, outerAt, clockBy, phase, registerSize, hi', gate, gatePhase, tapeWidth]
  unfold InWindow at hm
  split
  · split
    · omega
    · rename_i h
      have heq : (2 * ((i+k)%10240 - 9216))%512 = (2*(i+k))%512 := by omega
      exact congrArg outerAt heq
  · omega

theorem gateCheap (k i : Nat) (hi : i < 512)
    (hc : ¬(8705 ≤ k % 10240 ∧ k % 10240 ≤ 9727)) :
    block k (outerAt i) = outerAt ((i+k)%512) := by
  apply gateMiss _ _ hi
  unfold InWindow
  omega

theorem gateActiveLow (k i : Nat) (hi : i < 512) (hk : k%10240 = 9216)
    (bit : (i+k)%16 < 8) : block k (outerAt i) = .q := by
  apply gateHitLow _ _ hi _ bit
  unfold InWindow
  omega

end StateAvoidance.Counterexample
