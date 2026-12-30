import Std

/-!
Local parts of the proof for paired ears. The first proof uses a rooted
tree of triangles. The second proof gives a Hamiltonian path in the
two-layer graph on an arbitrary positive number of columns. The last
theorem is the numerical cancellation in the path bound.
-/

namespace PairedEars

inductive Slot where
  | side (bit : Bool)
  | branch (left right : Slot)

def mixed (a b c : Bool) : Prop := ¬(a = b ∧ b = c)

def permits : Slot → Bool → Prop
  | .side mark, x => x = mark
  | .branch l r, x =>
      ∃ a b, permits l a ∧ permits r b ∧ mixed a b x

theorem supplies (t : Slot) : ∃ x, permits t x := by
  induction t with
  | side b => exact ⟨b, rfl⟩
  | branch l r left right =>
    obtain ⟨a, ha⟩ := left
    obtain ⟨b, hb⟩ := right
    exact ⟨!a, a, b, ha, hb, by cases a <;> cases b <;> simp [mixed]⟩

/-- Root at the triangle next to the designated ear. Its remaining slots
    carry all other side prescriptions. The ear has two equal bits. -/
def cap (l r : Slot) (mark : Bool) : Prop :=
  ∃ a b c, permits l a ∧ permits r b ∧ mixed a b c ∧ mixed mark mark c

theorem cancelOrKeep (l r : Slot) : cap l r false ∨ cap l r true := by
  obtain ⟨a, ha⟩ := supplies l
  obtain ⟨b, hb⟩ := supplies r
  have h : cap l r a :=
    ⟨a, b, !a, ha, hb, by cases a <;> cases b <;> simp [mixed],
      by cases a <;> simp [mixed]⟩
  cases a
  · exact Or.inl h
  · exact Or.inr h

abbrev Cell := Bool × Nat

/-- Triangles numbered from 0 to n, first layer followed by reverse second. -/
def visit (n i : Nat) : Cell :=
  if i ≤ n then (false, i) else (true, 2*n+1-i)

def adjacent (a b : Cell) : Prop :=
  (a.1 ≠ b.1 ∧ a.2 = b.2) ∨
    (a.1 = b.1 ∧ (a.2+1 = b.2 ∨ b.2+1 = a.2))

theorem prism (n : Nat) :
    visit n 0 = (false, 0) ∧ visit n (2*n+1) = (true, 0) ∧
    (∀ i, i ≤ 2*n+1 → (visit n i).2 ≤ n) ∧
    (∀ row j, j ≤ n → ∃ i, i ≤ 2*n+1 ∧ visit n i = (row, j)) ∧
    (∀ i j, i ≤ 2*n+1 → j ≤ 2*n+1 → visit n i = visit n j → i = j) ∧
    (∀ i, i < 2*n+1 → adjacent (visit n i) (visit n (i+1))) := by
  refine ⟨by simp [visit], ?_, ?_, ?_, ?_, ?_⟩
  · simp [visit, show ¬ 2*n+1 ≤ n by omega]
  · intro i hi
    unfold visit
    split <;> simp <;> omega
  · intro row j hj
    cases row with
    | false => exact ⟨j, by omega, by simp [visit, hj]⟩
    | true =>
      refine ⟨2*n+1-j, by omega, ?_⟩
      simp [visit, show ¬ 2*n+1-j ≤ n by omega]
      omega
  · intro i j hi hj h
    unfold visit at h
    split at h <;> split at h <;> simp at h <;> omega
  · intro i hi
    unfold adjacent visit
    split <;> split <;> simp <;> omega

/-- The exact compensation in the path estimate. The variables are
    integers, so no convention on truncated subtraction is involved. -/
theorem cancellation (d k h b s c : Int)
    (count : c-1 ≤ d-2-(2*c-(k-2*s))+(h-s)-b) :
    3*(c-(k-2*s)-s) ≤ d-1-2*k+h-b := by
  omega

#print axioms cancelOrKeep
#print axioms prism
#print axioms cancellation

end PairedEars
