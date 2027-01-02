import Direct.SectionTransferFiber

/-!
# Counting components with invertible transfers

The raw block has rows in `I` and columns in `K`. The tested block is
obtained by applying one fixed transformation, for example by retaining
a full block and replacing a deficient block by zero. A change of the
tested block forces a change of some raw entry.

Fix all positions outside a selection of components. On the selected
components, start at `z` (usually all zeros) and switch one component at
a time to its value in `w`, in the given order. Suppose each raw entry
changes at most `b` times on every such path. Within the simultaneous
error budget, a selection larger than `b * |I| * |K|` must contain a
component with an assignment of at most half its uniform mass conditional
on full rank.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {A V I J K : Type} [LinearOrder A] {C : A → Type}

def prior (z w : Point C) (a : A) : Point C := fun d => if d < a then w d else z d
def through (z w : Point C) (a : A) : Point C := fun d => if d ≤ a then w d else z d

/-- Start and finish at the same fixed values outside the selected set. -/
def write (s : Finset A) (x w : Point C) : Point C :=
  fun a => if a ∈ s then w a else x a

/-- Per-entry changes along paths on any selected subfamily. The endpoints
agree outside the selection and start at `z` on the selected components. -/
def BoundedChanges (G : Point C × V → Matrix I K ℚ) (z : Point C) (b : ℕ) : Prop :=
  ∀ (s : Finset A) x w v i j, #(s.filter (fun a =>
    G (prior (write s x z) (write s x w) a, v) i j ≠
    G (through (write s x z) (write s x w) a, v) i j)) ≤ b

variable [Fintype I] [Fintype K]
    {G : Point C × V → Matrix I K ℚ} {z : Point C} {b : ℕ}

/-- Every step must be witnessed by at least one of the entries. -/
theorem BoundedChanges.count (bound : BoundedChanges G z b) {s : Finset A}
    {x w : Point C} {v : V}
    (moves : ∀ a ∈ s, G (prior (write s x z) (write s x w) a, v) ≠
      G (through (write s x z) (write s x w) a, v)) :
    #s ≤ b * Fintype.card I * Fintype.card K := by
  let steps (ij : I × K) := s.filter fun a =>
    G (prior (write s x z) (write s x w) a, v) ij.1 ij.2 ≠
    G (through (write s x z) (write s x w) a, v) ij.1 ij.2
  have cover : s ⊆ univ.biUnion steps := by
    intro a ha
    by_contra missed
    apply moves a ha
    apply Matrix.ext
    intro i j
    by_contra diff
    exact missed (mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨ha, diff⟩⟩)
  have le := (card_le_card cover).trans
    (card_biUnion_le_card_mul univ steps b (fun ij _ => bound s x w v ij.1 ij.2))
  rw [card_univ, Fintype.card_prod, mul_comm _ b, ← mul_assoc] at le
  exact le

variable [Fintype A] [∀ a, Fintype (C a)] [Fintype V] [Nonempty V] [Fintype J] [DecidableEq I]
    {B : Point C × V → Matrix I J ℚ} {R S : ℕ}

/-- The invertible case of the counting argument, on any selected family
of disjoint components small enough for the simultaneous error budget. -/
theorem invertible_count (s : Finset A) {base : Point C} {u : ∀ a, Rest C V a}
    {D : ∀ a, C a → Matrix I I ℚ} (readout : Matrix I K ℚ → Matrix I J ℚ)
    (read : ∀ p, B p = readout (G p)) (bound : BoundedChanges G z b)
    (dense : Fintype.card (Point C × V) ≤ R * #(fullWords B))
    (laws : ∀ a, Common (block B a) (base a) (u a) (D a))
    (rare : ∀ a, S * #(bad (block B a) (u a)) ≤ Fintype.card (Rest C V a))
    (vary : ∀ a, ∃ c d, D a c ≠ D a d) (units : ∀ a ∈ s, ∀ c, IsUnit (D a c))
    (margin : R * (#s * ∏ a ∈ s, Fintype.card (C a)) < S) :
    #s ≤ b * Fintype.card I * Fintype.card K := by
  obtain ⟨x, v, _, move⟩ := simultaneous s dense laws rare units margin
  have away (a : A) : ∃ c, D a (z a) ≠ D a c := by
    obtain ⟨c, d, diff⟩ := vary a
    by_cases eq : D a (z a) = D a c
    · exact ⟨d, fun e => diff (eq.symm.trans e)⟩
    · exact ⟨c, eq⟩
  choose w hw using away
  apply bound.count (x := x) (w := w) (v := v)
  intro a ha same
  let l := write s x z
  let r := write s x w
  have change : B (prior l r a, v) ≠ B (through l r a, v) := by
    apply move a ha
    · intro d hd
      simp [prior, l, r, write, hd]
    · intro d hd
      simp [prior, through, lt_iff_le_and_ne, hd]
    · simpa [prior, through, l, r, write, ha] using hw a
  exact change ((read _).trans ((congrArg readout same).trans (read _).symm))

/-- Every component admits a varying transfer. The mass bound for a
singular assignment is expressed against the same full event for all of
them. The supplied point witnesses nonempty assignment types. -/
theorem family_transfers (start : Point C)
    (dense : Fintype.card (Point C × V) ≤ R * #(fullWords B))
    (σ : ∀ a, C a → C a)
    (pairs : ∀ a, R * S * #(badPairs (block B a)) ≤
      Fintype.card (Rest C V a) * Fintype.card (Rest C V a))
    (many : ∀ a, Fintype.card (C a × Rest C V a) < S * #(changes (block B a) (σ a)))
    (half : 2 * R ≤ S) :
    ∃ (base : Point C) (u : ∀ a, Rest C V a) (D : ∀ a, C a → Matrix I I ℚ),
      (∀ a, Common (block B a) (base a) (u a) (D a)) ∧
      (∀ a, S * #(bad (block B a) (u a)) ≤ Fintype.card (Rest C V a)) ∧
      (∀ a, ∃ c d, D a c ≠ D a d) ∧
      ∀ a c, ¬ IsUnit (D a c) → 2 * Fintype.card (C a) * #(fullFiber (block B a) c) ≤
        #(fullWords B) := by
  have each (a : A) : ∃ c u D, Common (block B a) c u D ∧
      S * #(bad (block B a) u) ≤ Fintype.card (Rest C V a) ∧
      (∃ x y, D x ≠ D y) ∧
      ∀ y, ¬ IsUnit (D y) → 2 * Fintype.card (C a) * #(fullFiber (block B a) y) ≤
        #(fullWords B) := by
    letI : Nonempty (C a) := ⟨start a⟩
    letI : Nonempty (Rest C V a) := ⟨outside a start (Classical.arbitrary V)⟩
    obtain ⟨c, u, D, law, rare, ⟨x, diff⟩, singular⟩ :=
      transfer_at_rates (block_dense dense a) (pairs a) (many a) half
    exact ⟨c, u, D, law, rare, ⟨x, σ a x, diff⟩,
      fun y bad => (singular y bad).trans_eq (block_count B a)⟩
  choose base u D data using each
  exact ⟨base, u, D, fun a => (data a).1, fun a => (data a).2.1,
    fun a => (data a).2.2.1, fun a => (data a).2.2.2⟩

/-- A direct alternative from the rank and change frequencies. No transfer
matrices need to be supplied. The conclusion counts selected components or
exhibits a deficient marginal on the one global full-rank event. -/
theorem count_or_deficit (s : Finset A) (readout : Matrix I K ℚ → Matrix I J ℚ)
    (read : ∀ p, B p = readout (G p)) (bound : BoundedChanges G z b)
    (dense : Fintype.card (Point C × V) ≤ R * #(fullWords B))
    (σ : ∀ a, C a → C a)
    (pairs : ∀ a, R * S * #(badPairs (block B a)) ≤
      Fintype.card (Rest C V a) * Fintype.card (Rest C V a))
    (many : ∀ a, Fintype.card (C a × Rest C V a) < S * #(changes (block B a) (σ a)))
    (half : 2 * R ≤ S)
    (margin : R * (#s * ∏ a ∈ s, Fintype.card (C a)) < S) :
    #s ≤ b * Fintype.card I * Fintype.card K ∨
      ∃ a ∈ s, ∃ c, 2 * Fintype.card (C a) * #(fullFiber (block B a) c) ≤ #(fullWords B) := by
  obtain ⟨base, u, D, laws, rare, vary, singular⟩ := family_transfers z dense σ pairs many half
  by_cases units : ∀ a ∈ s, ∀ c, IsUnit (D a c)
  · exact Or.inl (invertible_count s readout read bound dense laws rare vary units margin)
  right
  by_contra no
  apply units
  intro a ha c
  by_contra bad
  exact no ⟨a, ha, c, singular a c bad⟩

end Direct.Section.Transfer
