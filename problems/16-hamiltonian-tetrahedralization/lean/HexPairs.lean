import Lean

/-!
Pairing and imbalance arguments in the hexagonal disk construction.
The permutation P lists the mates in linear order around the boundary.
-/
namespace HexPairs

structure CircularPairs (n : Nat) where
  p : Nat → Nat
  within : ∀ i, i < n → p i < n
  mate : ∀ i, i < n → p (p i) = i
  distinct : ∀ i, i < n → p i ≠ i
  planar : ∀ a b c d, a < b → b < c → c < d → d < n → p a = c → p b ≠ d

/-- A pair contains its entire open interval of labels along with their mates. -/
theorem between {n : Nat} (h : CircularPairs n) {i k : Nat}
    (hk : k < n) (him : h.p i = k) {j : Nat} (l : i < j) (r : j < k) :
    i < h.p j ∧ h.p j < k := by
  have hj : j < n := by omega
  have hi : i < n := by omega
  have inv := h.mate j hj
  have out := h.within j hj
  constructor
  · by_cases lt : h.p j < i
    · exact False.elim (h.planar (h.p j) i j k lt l r hk inv him)
    by_cases eq : h.p j = i
    · rw [eq,him] at inv
      omega
    omega
  · by_cases lt : k < h.p j
    · exact False.elim (h.planar i j k (h.p j) l r lt out him rfl)
    by_cases eq : h.p j = k
    · have e := h.mate i hi
      rw [him] at e
      rw [eq] at inv
      omega
    omega

theorem short_pair {n : Nat} (h : CircularPairs n) (len : Nat) :
    ∀ i k, i < k → k < n → h.p i = k → k-i ≤ len →
    ∃ j, j+1 < n ∧ h.p j = j+1 := by
  induction len with
  | zero => intros; omega
  | succ len ih =>
    intro i k lt endk paired bound
    by_cases adj : k = i+1
    · exact ⟨i, by omega, by omega⟩
    obtain ⟨_,sm⟩ := between h endk paired
      (j := i+1) (by omega) (by omega)
    have l := (between h endk paired
      (j := i+1) (by omega) (by omega)).1
    have ne := h.distinct (i+1) (by omega)
    exact ih (i+1) (h.p (i+1)) (by omega) (by omega) rfl (by omega)

theorem consecutive {n : Nat} (h : CircularPairs n) (pos : 0 < n) :
    ∃ j, j+1 < n ∧ h.p j = j+1 := by
  have l := h.within 0 pos
  have z := h.distinct 0 pos
  exact short_pair h n 0 (h.p 0) (by omega) l rfl (by omega)

/-- Each consecutive pair is closed by one of the two shifted caps. -/
theorem hexagon (h : CircularPairs 6) :
    ∃ shift ear : Nat, shift ≤ 1 ∧ ear < 3 ∧
      h.p (2*ear+shift) = (2*ear+shift+1)%6 := by
  obtain ⟨i,lt,eq⟩ := consecutive h (by decide)
  refine ⟨i%2, i/2, by omega, by omega, ?_⟩
  rw [show 2*(i/2)+i%2=i by omega, Nat.mod_eq_of_lt lt]
  exact eq

/-- At a nonroot ear one fixed exit faces its predecessor or its successor.
If two senses differ, one choice of root receives both exits. -/
def receiving (x y z : Bool) : Bool :=
  ((!y && z) || (!z && x) || (!x && y))

theorem mixed (x y z : Bool) (h : ¬ (x=y ∧ y=z)) :
    receiving x y z = true := by
  cases x <;> cases y <;> cases z <;> first | rfl | simp_all

/-- With sides in order 0,1,2,3 and cap pairs (0,3),(1,2), the inside
must match 0 to 1. Position 3 is already its partner in the cap. -/
theorem closing (h : CircularPairs 4) (separate : h.p 0 ≠ 3) :
    h.p 0 = 1 ∧ h.p 2 = 3 := by
  have bd := h.within 0 (by decide)
  have z := h.distinct 0 (by decide)
  have a : h.p 0 = 1 := by
    by_cases k : h.p 0 = 2
    · have neq := h.distinct 1 (by decide)
      have l := between h (by decide : 2 < 4) k
        (j := 1) (by decide) (by decide)
      omega
    omega
  refine ⟨a,?_⟩
  have b := h.mate 0 (by decide)
  rw [a] at b
  have q := h.within 2 (by decide)
  have ne := h.distinct 2 (by decide)
  have m := h.mate 2 (by decide)
  by_cases k : h.p 2 = 0
  · rw [k,a] at m; contradiction
  by_cases k : h.p 2 = 1
  · rw [k,b] at m; contradiction
  omega

/-- Number of single passages required by the bipartition count. -/
theorem surplus (black white internal : Nat)
    (b : 3*black = internal+6) (w : 3*white = internal) :
    black = white+2 := by omega

/-- A two-color alternating path has imbalance at most one. -/
def altColors : List Bool → Prop
  | [] => True
  | [_] => True
  | x::y::xs => x ≠ y ∧ altColors (y::xs)

def balance : List Bool → Int
  | [] => 0
  | x::xs => (if x then 1 else -1) + balance xs

theorem alternating (l : List Bool) (h : altColors l) :
    -1 ≤ balance l ∧ balance l ≤ 1 := by
  match l with
  | [] => decide
  | [x] => cases x <;> decide
  | x::y::xs =>
    have t : altColors xs := by
      cases xs with
      | nil => trivial
      | cons z zs => exact h.2.2
    have b := alternating xs t
    have xy := h.1
    cases x <;> cases y <;> simp_all [balance] <;> omega

#print axioms between
#print axioms consecutive
#print axioms hexagon
#print axioms mixed
#print axioms closing
#print axioms surplus
#print axioms alternating

end HexPairs
