import Std

namespace Adam.ChainThreshold

/-- One optional box and j labeled, required boxes. -/
def h : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | m+1, j+1 => (j+2)*h m (j+1)+(j+1)*h m j

def Increasing (m t : Nat) : Prop := ∀ j, j < t → h m j ≤ h m (j+1)

theorem zeroBox (m : Nat) : h m 0 = 1 := by cases m <;> rfl

theorem persists {m t : Nat} (up : Increasing m t) : Increasing (m+1) t := by
  intro j hj
  cases j with
  | zero =>
    simp [h, zeroBox]
  | succ i =>
    have a := up i (by omega)
    have b := up (i+1) hj
    change (i+2)*h m (i+1)+(i+1)*h m i ≤
      (i+3)*h m (i+2)+(i+2)*h m (i+1)
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) b) (Nat.mul_le_mul (by omega) a)

theorem fromSeven (k : Nat) : Increasing (7+k) 5 := by
  induction k with
  | zero =>
    intro j hj
    have cases' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases' with e|e|e|e|e <;> subst j <;> decide
  | succ k ih => exact persists ih

theorem sixFails : h 6 5 < h 6 4 := by decide
#print axioms persists
#print axioms fromSeven
#print axioms sixFails
end Adam.ChainThreshold
