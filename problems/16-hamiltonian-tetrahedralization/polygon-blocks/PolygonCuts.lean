/-!
The choice of a diagonal in a triangulated polygon.
For n > 0 there are n diagonal cuts. The n+2 arms have indices
0,...,n+1, and the n+1 intervening edges have indices 0,...,n.
A true value of a denotes a long or mixed arm. A true value of d
denotes an edge bearing a further sector.
-/
namespace PolygonCuts

inductive Side
| short
| long
| firstBranch
| continuation
| laterBranch
deriving DecidableEq

def side (outer extra strong : Bool) : Side :=
  if outer then
    if extra then .firstBranch else if strong then .long else .short
  else
    if extra then .laterBranch else .continuation

def good : Side → Prop
  | .long | .firstBranch | .laterBranch => True
  | _ => False

theorem extra_good (outer strong : Bool) :
    good (side outer true strong) := by
  cases outer <;> simp [good, side]

theorem end_good (extra : Bool) :
    good (side true extra true) := by
  cases extra <;> simp [good, side]

def selected (n : Nat) (a d : Nat → Bool) (j : Nat) : Prop :=
  a (j+1) = true ∨
  good (side (j == 0) (d j) (a 0)) ∨
  good (side (j+1 == n) (d (j+1)) (a (n+1)))

theorem fan_or_cut (n : Nat) (n_pos : 0 < n) (a d : Nat → Bool) :
    (∃ j, j < n ∧ selected n a d j) ∨
    ((∀ i, i < n + 2 → a i = false) ∧ (∀ i, i < n + 1 → d i = false)) := by
  by_cases h : ∃ j, j < n ∧ selected n a d j
  · exact Or.inl h
  right
  have no (j : Nat) (hj : j < n) : ¬ selected n a d j := by
    intro u
    exact h ⟨j, hj, u⟩
  constructor
  · intro i hi
    cases ha : a i with
    | false => rfl
    | true =>
      exfalso
      by_cases first : i = 0
      · subst i
        apply no 0 n_pos
        right
        left
        rw [ha]
        exact end_good _
      by_cases last : i = n+1
      · subst i
        apply no (n-1) (by omega)
        right
        right
        have eq : n-1+1 = n := by omega
        rw [eq, ha, beq_self_eq_true]
        exact end_good _
      apply no (i-1) (by omega)
      left
      rwa [show i-1+1=i by omega]
  · intro i hi
    cases hd : d i with
    | false => rfl
    | true =>
      exfalso
      by_cases last : i = n
      · subst i
        apply no (n-1) (by omega)
        right
        right
        rw [show n-1+1=n by omega, hd]
        exact extra_good _ _
      apply no i (by omega)
      right
      left
      rw [hd]
      exact extra_good _ _

/-- Exchange the two ends of a six-port strip. -/
def mirror (ij : Nat × Nat) : Nat × Nat :=
  let a := (ij.1 + 3) % 6
  let b := (ij.2 + 3) % 6
  (min a b, max a b)

def reverseTwo (p q : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  let x := mirror p
  let y := mirror q
  if x.1 < y.1 then (x,y) else (y,x)

theorem reverse_losses :
    reverseTwo (0,4) (1,5) = ((1,3),(2,4)) ∧
    reverseTwo (1,4) (2,5) = ((1,4),(2,5)) ∧
    reverseTwo (1,3) (2,4) = ((0,4),(1,5)) := by decide

/-- Each conjunction gives the two spokes of one of the three
candidate triangles. -/
def corners (p : Nat → Prop) :=
  (p 0 ∧ p 1) ∧ (p 1 ∧ p 2) ∧ (p 3 ∧ p 4)

def count (p : Nat → Bool) :=
  (p 0).toNat + (p 1).toNat + (p 2).toNat + (p 3).toNat + (p 4).toNat

theorem at_most_four (x y : Nat → Bool) (hx : count x ≤ 2) (hy : count y ≤ 2) :
    ¬ corners (fun i => x i = true ∨ y i = true) := by
  have pair (i : Nat) (h : x i = true ∨ y i = true) :
      1 ≤ (x i).toNat + (y i).toNat := by
    rcases h with h | h <;> simp [h]
  rintro ⟨⟨h0,h1⟩,⟨_,h2⟩,⟨h3,h4⟩⟩
  have f0 := pair 0 h0
  have f1 := pair 1 h1
  have f2 := pair 2 h2
  have f3 := pair 3 h3
  have f4 := pair 4 h4
  unfold count at *
  omega

#print axioms extra_good
#print axioms end_good
#print axioms fan_or_cut
#print axioms reverse_losses
#print axioms at_most_four
end PolygonCuts
