import Std

namespace GirthDisk

/-- Bounds for the graph induced on the surviving interior vertices after peeling.
The cases of at most two vertices only use simplicity. -/
structure CoreEdges (n e : Nat) : Prop where
  single : n ≤ 1 → e = 0
  pair : n = 2 → e ≤ 1
  planar : 3 ≤ n → e + 4 ≤ 2*n

/-- Degree sum and the planar disk edge bound for girth at least four. -/
theorem four_disk {b n e t c : Nat}
    (rim : b ≤ 9) (core : CoreEdges n e) (degree : 4*n ≤ 2*e+t)
    (disk : 2*(b+c+t+e)+b+4 ≤ 4*(b+n)) :
    n ≤ 1 ∧ (n = 1 → c = 0) ∧ c ≤ 2 := by
  obtain ⟨hs, hp, hg⟩ := core
  constructor
  · by_cases h : 3 ≤ n
    · specialize hg h
      omega
    · by_cases h' : n = 2
      · specialize hp h'
        omega
      · omega
  · constructor
    · intro h
      specialize hs (by omega)
      omega
    · omega

/-- Degree sum and the planar disk edge bound for girth at least five. -/
theorem five_disk {b n e t c : Nat}
    (rim : b ≤ 13) (core : CoreEdges n e) (degree : 4*n ≤ 2*e+t)
    (disk : 3*(c+t+e)+5 ≤ b+5*n) :
    n ≤ 1 ∧ (n = 1 → c = 0) ∧ c ≤ 2 := by
  obtain ⟨hs, hp, hg⟩ := core
  constructor
  · by_cases h : 3 ≤ n
    · specialize hg h
      omega
    · by_cases h' : n = 2
      · specialize hp h'
        omega
      · omega
  · constructor
    · intro h
      specialize hs (by omega)
      omega
    · omega

/-- Positivity of 1/a + 1/b + 1/c − 1/2 after clearing positive denominators. -/
def PositiveTriple (a b c : Nat) : Prop := a*b*c < 2*(a*b+a*c+b*c)

private theorem box_bound {a b c A B C : Nat} (ha : A ≤ a) (hb : B ≤ b)
    (hc : C ≤ c) (hbase : 2*(A*B+A*C+B*C) ≤ A*B*C)
    (hab : 2*(A+B) ≤ A*B) (hac : 2*(A+C) ≤ A*C) (hbc : 2*(B+C) ≤ B*C)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C) : ¬PositiveTriple a b c := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h₁ := Nat.mul_le_mul_right x hbc
  have h₂ := Nat.mul_le_mul_right y hac
  have h₃ := Nat.mul_le_mul_right z hab
  have h₄ := Nat.mul_le_mul_right (x*y) hC
  have h₅ := Nat.mul_le_mul_right (x*z) hB
  have h₆ := Nat.mul_le_mul_right (y*z) hA
  intro h
  simp only [PositiveTriple, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] at *
  omega

theorem curvature_triples {a b c : Nat} (ha : 5 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (pos : PositiveTriple a b c) :
    a = 5 ∧ ((b = 5 ∧ c ≤ 9) ∨ (b = 6 ∧ c ≤ 7)) := by
  have h₁ : ¬(6 ≤ a) := fun h => box_bound (A:=6) (B:=6) (C:=6)
    h (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) pos
  have h₂ : ¬(7 ≤ b) := fun h => box_bound (A:=5) (B:=7) (C:=7)
    ha h (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) pos
  have h₃ : ¬(10 ≤ c) := fun h => box_bound (A:=5) (B:=5) (C:=10)
    ha (by omega) h (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) pos
  have h₄ : 6 ≤ b → ¬(8 ≤ c) := fun hb h => box_bound (A:=5) (B:=6) (C:=8)
    ha hb h (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) pos
  omega

#print axioms four_disk
#print axioms five_disk
#print axioms curvature_triples

end GirthDisk
