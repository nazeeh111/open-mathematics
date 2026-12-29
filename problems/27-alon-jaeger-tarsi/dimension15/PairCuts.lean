import Init

/-!
# A pair of obstructions for the dimension-fifteen table

A member of a list records the number of columns on one side of a cut.
Repeating a member accounts for its multiplicity after clearing rational
weights. The Python checker obtains the two fractions from the JSON file.
This file proves that no nonempty lists have the required averages.
-/

namespace PairCuts

def crosses (c : Fin 16) : Nat := c.val * (15 - c.val)
def inside (c : Fin 16) : Nat := c.val * (c.val - 1) / 2

theorem pointwise (c : Fin 16) :
    crosses c ≤ 14 + 12 * inside c ∧ crosses c ≤ 56 := by
  exact (by decide +kernel :
    ∀ i : Fin 16, crosses i ≤ 14 + 12 * inside i ∧ crosses i ≤ 56) c

def total (f : Fin 16 → Nat) : List (Fin 16) → Nat
  | [] => 0
  | c :: cs => f c + total f cs

theorem averaged (cs : List (Fin 16)) :
    total crosses cs ≤ 14 * cs.length + 12 * total inside cs ∧
    total crosses cs ≤ 56 * cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have h := pointwise c
    have hw := Nat.add_le_add h.1 ih.1
    have hv := Nat.add_le_add h.2 ih.2
    rw [Nat.add_add_add_comm, Nat.add_comm 14 (14 * cs.length),
        ← Nat.mul_succ, ← Nat.mul_add] at hw
    rw [Nat.add_comm 56 (56 * cs.length), ← Nat.mul_succ] at hv
    exact ⟨hw, hv⟩

def den : Nat := 507482726011660664823158223767437712728
def numW : Nat := 12992828584790231446881490265508566780265
def numV : Nat := 43203791084740410502885984008265959709365

-- Expand the scaling step here to keep the four checks axiom-free.
private theorem scale (d limit n : Nat) : d * (limit * n) = d * limit * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ limit, Nat.mul_add, ih, Nat.mul_succ]

private theorem excess {n limit b d p : Nat} (hn : 0 < n)
    (hb : b ≤ limit * n) (hp : d * limit < p) (eq : d * b = p * n) : False := by
  have lt : d * b < p * n := calc
    d * b ≤ d * (limit * n) := Nat.mul_le_mul_left d hb
    _ = d * limit * n := scale d limit n
    _ < p * n := Nat.mul_lt_mul_of_pos_right hp hn
  exact (Nat.ne_of_lt lt) eq

/-- W has no internal pair of weight nine, but too many crossing pairs. -/
theorem no_W : ¬ ∃ cs : List (Fin 16), 0 < cs.length ∧ total inside cs = 0 ∧
    den * total crosses cs = numW * cs.length := by
  rintro ⟨cs, hp, hi, he⟩
  have h := (averaged cs).1
  rw [hi, Nat.mul_zero, Nat.add_zero] at h
  exact excess hp h (by decide +kernel) he

/-- V has more crossing pairs than a balanced cut permits. -/
theorem no_V : ¬ ∃ cs : List (Fin 16), 0 < cs.length ∧
    den * total crosses cs = numV * cs.length := by
  rintro ⟨cs, hp, he⟩
  have h := (averaged cs).2
  exact excess hp h (by decide +kernel) he

#print axioms pointwise
#print axioms averaged
#print axioms no_W
#print axioms no_V

end PairCuts
