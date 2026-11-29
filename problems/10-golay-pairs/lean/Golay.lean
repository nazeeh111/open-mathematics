import Std

namespace Golay

/-- Only coordinates below n occur in the length-n predicate. -/
abbrev Row := Nat → Int

def corr (n k : Nat) (x : Row) : Int :=
  ((List.range (n - k)).map fun i => x i * x (i+k)).sum

def binary (n : Nat) (x : Row) : Prop :=
  ∀ i, i < n → x i = 1 ∨ x i = -1

def complementary (n : Nat) (x y : Row) : Prop :=
  ∀ k, 0 < k → k < n → corr n k x + corr n k y = 0

def family (n : Nat) : Prop :=
  ∃ a b c : Nat, n = 2^a * 10^b * 26^c

/-- Entry 10 asks for this proposition or its negation. -/
def OutsideWitness : Prop :=
  ∃ n, 0 < n ∧ ¬family n ∧ ∃ x y, binary n x ∧ binary n y ∧ complementary n x y

def rowA (m j : Nat) : Int := if m.testBit j then -1 else 1

/-- Inverse of j ↦ 23*j+h modulo 106 (23*83 ≡ 1). -/
def sourceIndex (h i : Nat) := (83 * (i + 106 - h)) % 106

def rowB (m h : Nat) (e : Int) (i : Nat) : Int :=
  let j := sourceIndex h i
  e * (if j % 2 = 0 then 1 else -1) * rowA m j

theorem sourceIndex_correct (h : Fin 106) (j : Fin 106) :
    sourceIndex h ((23 * j.val + h.val) % 106) = j.val := by
  unfold sourceIndex
  omega

private theorem failAt (m h : Nat) (e : Int) (k : Nat)
    (hk : 0 < k) (hlt : k < 106)
    (hbad : corr 106 k (rowA m) + corr 106 k (rowB m h e) ≠ 0) :
    ¬ complementary 106 (rowA m) (rowB m h e) :=
  fun ok => hbad (ok k hk hlt)

theorem pair1 : ¬ complementary 106 (rowA 13744997680842415080923329506062)
    (rowB 13744997680842415080923329506062 87 1) :=
  failAt _ _ _ 105 (by decide) (by decide) (by decide)

theorem pair2 : ¬ complementary 106 (rowA 45131587558751544818782230567518)
    (rowB 45131587558751544818782230567518 33 1) :=
  failAt _ _ _ 105 (by decide) (by decide) (by decide)

theorem pair3 : ¬ complementary 106 (rowA 332314219766687667179629462853)
    (rowB 332314219766687667179629462853 3 (-1)) :=
  failAt _ _ _ 105 (by decide) (by decide) (by decide)

theorem pair4 : ¬ complementary 106 (rowA 55103358605353619565033847182206)
    (rowB 55103358605353619565033847182206 15 1) :=
  failAt _ _ _ 102 (by decide) (by decide) (by decide)

#print axioms sourceIndex_correct
#print axioms pair1
#print axioms pair2
#print axioms pair3
#print axioms pair4

end Golay

namespace Golay

/-- The lag n-1-d sees only positions already assigned after extending depth d. -/
theorem corr_agree_ends (n d : Nat) (x y : Row)
    (he : ∀ j, j < n → (j ≤ d ∨ n - 1 - d ≤ j) → x j = y j) :
    corr n (n - 1 - d) x = corr n (n - 1 - d) y := by
  unfold corr
  congr 1
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  rw [he j (by omega) (Or.inl (by omega)),
      he (j + (n - 1 - d)) (by omega) (Or.inr (by omega))]

/-- An unsuccessful test at a positive newly determined lag rules out
every completion, independently of the values stored in the interior. -/
theorem prune (n d : Nat) (fixed partialRow : Row)
    (hk : 0 < n - 1 - d)
    (bad : corr n (n - 1 - d) fixed + corr n (n - 1 - d) partialRow ≠ 0) :
    ∀ y, (∀ j, j < n → (j ≤ d ∨ n - 1 - d ≤ j) → partialRow j = y j) →
      ¬complementary n fixed y := by
  intro y he ok
  apply bad
  rw [corr_agree_ends n d partialRow y he]
  exact ok _ hk (by omega)

#print axioms prune

end Golay

namespace Golay

/-- A length-106 binary row with t negative signs has sum 106-2*t.
This encoding also applies to the alternating row. -/
def signedSum (t : Fin 107) : Int := 106 - 2 * (t.val : Int)

private theorem natSquare (a : Int) : a ^ 2 = ((a.natAbs * a.natAbs : Nat) : Int) := by
  rw [Int.natCast_mul, Int.pow_succ]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rcases Int.natAbs_eq a with h | h
  · exact congr (congrArg (fun z : Int => (z * ·)) h) h
  · calc
      a * a = (- (a.natAbs : Int)) * (- (a.natAbs : Int)) := congr (congrArg (fun z : Int => (z * ·)) h) h
      _ = _ := Int.neg_mul_neg _ _

private theorem options (s u : Fin 107)
    (eqn : signedSum s ^ 2 + signedSum u ^ 2 = 212) :
    signedSum s = -14 ∨ signedSum s = -4 ∨ signedSum s = 4 ∨ signedSum s = 14 := by
  let a := (signedSum s).natAbs
  let b := (signedSum u).natAbs
  rw [natSquare, natSquare] at eqn
  have he : a*a + b*b = 212 := by dsimp [a,b]; omega
  have bound (x : Nat) (hx : x*x ≤ 212) : x < 15 := by
    apply Nat.lt_of_not_ge
    intro hn
    have := Nat.mul_le_mul hn hn
    omega
  have ha := bound a (by omega)
  have hb := bound b (by omega)
  have table : ∀ i j : Fin 15, i.val*i.val+j.val*j.val = 212 →
      i.val = 4 ∨ i.val = 14 := by decide
  have hab := table ⟨a,ha⟩ ⟨b,hb⟩ he
  change a = 4 ∨ a = 14 at hab
  have hs := Int.natAbs_eq (signedSum s)
  change signedSum s = (a : Int) ∨ signedSum s = - (a : Int) at hs
  omega

/-- Arithmetic consequence of the necessary spectral identities at +1,-1.
s,t count negatives for the chosen row and its alternating version; u,v
count negatives for the other row and its alternating version. -/
theorem layer_options (s t u v : Fin 107) (evenSum oddSum : Int)
    (plus : signedSum s ^ 2 + signedSum u ^ 2 = 212)
    (minus : signedSum t ^ 2 + signedSum v ^ 2 = 212)
    (p : evenSum + oddSum = signedSum s)
    (m : evenSum - oddSum = signedSum t)
    (parity : evenSum % 2 = 1) :
    (evenSum = -9 ∨ evenSum = -5 ∨ evenSum = 5 ∨ evenSum = 9) ∧
    (oddSum = -9 ∨ oddSum = -5 ∨ oddSum = 5 ∨ oddSum = 9) := by
  have hs := options s u plus
  have ht := options t v minus
  rcases hs with h | h | h | h <;> rcases ht with h' | h' | h' | h' <;>
    rw [h] at p <;> rw [h'] at m <;> omega

#print axioms layer_options

end Golay
