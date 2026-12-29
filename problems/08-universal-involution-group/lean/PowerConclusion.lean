import PowerData

/-!
Assemble the certificate. Invalid or unused indices evaluate to the
empty relation, and give neither equations nor privileges to the input.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

open Grid

def base (i : Nat) : Row := if i < baseCount then readRow (rowCode i) else []
def extra (i : Nat) : Row := if i < extraCount then readRow (extraCode i) else []
def rows (i : Nat) : Row :=
  if i < baseCount then base i else extra (i - baseCount)

def mult (i : Nat) := readProof (proofCode i)
def how (i j : Nat) := readLeaf (leafCode (266 * i + j))
def expansion (i : Index) := readPair (pairCode i.val)

def unaryTest (a q : Cols) (i : Nat) := tests a q (base i) (mult i)
def caseTest (a : Cols) (width i : Nat) :=
  covers a width base block (extra i) (how i)
def pairTest (a : Two → Nat) (b : Cols) (i : Index) :=
  ready a b rows i (expansion i)

structure Relations (G : GridData) (width : Nat) : Prop where
  squares : ∀ i < baseCount, unaryTest G.a G.q i = true
  heads : ∀ i < extraCount, caseTest G.a width i = true

variable {G : GridData} {width : Nat}

theorem Relations.valid_base (v : Relations G width) : ValidBase base := by
  intro i
  by_cases h : i < baseCount
  · have p := v.squares i h
    simp only [unaryTest, tests, Bool.and_eq_true] at p
    simp only [valid, Bool.and_eq_true]
    exact ⟨p.1.1.1,p.1.2⟩
  · simp [base,h,valid,degree,regular]

theorem Relations.valid_extra (v : Relations G width) : ValidBase extra := by
  intro i
  by_cases h : i < extraCount
  · have p := v.heads i h
    simp only [caseTest,covers,Bool.and_eq_true] at p
    exact p.1.1
  · simp [extra,h,valid,degree,regular]

theorem Relations.valid_rows (v : Relations G width) : ValidBase rows := by
  intro i
  unfold rows
  split
  · exact v.valid_base _
  · exact v.valid_extra _

theorem Relations.zero_base (v : Relations G width)
    {A : Type} (C : Coordinates table A) (i : Nat) : Vanishes C (base i) := by
  by_cases h : i < baseCount
  · exact tests_sound C G _ _ (v.squares i h)
  · intro x _ _
    simp [base,h,row]

theorem Relations.zero_extra (v : Relations G width)
    (span : ∀ x, Compatible marksBefore x → charge table.weight x letters ≤ 9 →
      ∃ k < width, bit G.a k = x)
    {A : Type} (C : Coordinates table A) (i : Nat) : Vanishes C (extra i) := by
  by_cases h : i < extraCount
  · exact covers_sound C span v.valid_base (v.zero_base C) (v.heads i h)
  · intro x _ _
    simp [extra,h,row]

theorem conclude (G : GridData) (B : BinaryData) (width : Nat)
    (span : ∀ x, Compatible marksBefore x → charge table.weight x letters ≤ 9 →
      ∃ k < width, bit G.a k = x)
    (v : Relations G width)
    (pair : ∀ i, pairTest B.a B.ans i = true) : Admissible table := by
  refine all_pairs B v.valid_rows ?_ (fun i => ⟨expansion i,pair i⟩)
  intro A C i
  unfold rows
  split
  · exact v.zero_base C _
  · exact v.zero_extra span C _

#print axioms conclude

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
