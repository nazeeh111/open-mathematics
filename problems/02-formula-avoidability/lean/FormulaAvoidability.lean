import Std

namespace FormulaAvoidability

abbrev InfiniteWord (α : Type) := Nat → α

def Factor (word : InfiniteWord α) (fragment : List α) : Prop :=
  ∃ start : Nat, ∀ i : Fin fragment.length, word (start + i.val) = fragment.get i

def Occurs (word : InfiniteWord α) : Prop :=
  ∃ a b c d : List α, a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
    Factor word (a ++ b ++ c ++ d ++ a ++ d ++ c) ∧
    Factor word (c ++ d ++ a ++ d ++ c ++ b ++ a)

def Avoids (word : InfiniteWord α) : Prop := ¬ Occurs word

def BinaryAvoidable : Prop := ∃ word : InfiniteWord (Fin 2), Avoids word

/-- Both fragments use the same middle and the same images of A and B. -/
theorem occurs_iff_shared_middle (word : InfiniteWord α) :
    Occurs word ↔
      ∃ a b middle : List α, a ≠ [] ∧ b ≠ [] ∧
        (∃ c d : List α, c ≠ [] ∧ d ≠ [] ∧ middle = c ++ d ++ a ++ d ++ c) ∧
        Factor word (a ++ b ++ middle) ∧ Factor word (middle ++ b ++ a) := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, first, second⟩
    exact ⟨a, b, c ++ d ++ a ++ d ++ c, ha, hb, ⟨c, d, hc, hd, rfl⟩,
      by simpa only [List.append_assoc] using first, second⟩
  · rintro ⟨a, b, _, ha, hb, ⟨c, d, hc, hd, rfl⟩, first, second⟩
    exact ⟨a, b, c, d, ha, hb, hc, hd, by simpa only [List.append_assoc] using first, second⟩

/-- Three copies of a split block followed by its first part give identical
instances of the two fragments under A = C = r and B = D = s. -/
theorem occurs_of_split_cube {word : InfiniteWord α} {r s : List α}
    (rNonempty : r ≠ []) (sNonempty : s ≠ [])
    (factor : Factor word ((r ++ s) ++ (r ++ s) ++ (r ++ s) ++ r)) :
    Occurs word := by
  have instanceFactor : Factor word (r ++ s ++ r ++ s ++ r ++ s ++ r) := by
    simpa only [List.append_assoc] using factor
  exact ⟨r, s, r, s, rNonempty, sNonempty, rNonempty, sNonempty,
    instanceFactor, instanceFactor⟩

/-- A power of exponent 3 + 1/p is three copies of a length-p block followed
by its first letter. The period p may be greater than the least period. -/
theorem occurs_of_three_plus_period {word : InfiniteWord α} {p : Nat}
    (period : 2 ≤ p) (first : α) (rest : List α)
    (length : (first :: rest).length = p)
    (factor : Factor word
      ((first :: rest) ++ (first :: rest) ++ (first :: rest) ++ [first])) :
    Occurs word := by
  have restNonempty : rest ≠ [] := by
    intro empty
    simp [empty] at length
    omega
  exact occurs_of_split_cube (r := [first]) (s := rest) (by simp) restNonempty factor

def EventuallyPeriodic (word : InfiniteWord α) : Prop :=
  ∃ start period : Nat, 0 < period ∧ ∀ i, word (start + i + period) = word (start + i)

/-- An eventually periodic tail supplies a shared witness by taking each variable
to be one copy of the repeating block. -/
theorem occurs_of_eventuallyPeriodic {word : InfiniteWord α}
    (periodic : EventuallyPeriodic word) : Occurs word := by
  obtain ⟨start, period, positive, repeats⟩ := periodic
  let block := List.ofFn fun i : Fin period => word (start + i.val)
  have nonempty : block ≠ [] := by
    intro empty
    have length : block.length = period := by simp [block]
    simp [empty] at length
    omega
  have blockLength : block.length = period := by simp [block]
  have step {fragment : List α} (occ : ∀ i : Fin fragment.length,
      word (start + i.val) = fragment.get i) :
      ∀ i : Fin (block ++ fragment).length,
        word (start + i.val) = (block ++ fragment).get i := by
    intro i
    have hi := i.isLt
    simp only [List.length_append, blockLength] at hi
    change word (start + i.val) = (block ++ fragment)[i.val]
    by_cases left : i.val < period
    · rw [List.getElem_append_left (by omega : i.val < block.length)]
      simp [block]
    · rw [List.getElem_append_right (by omega : block.length ≤ i.val)]
      have earlier := occ ⟨i.val - period, by omega⟩
      change _ = fragment[i.val - period] at earlier
      have position : start + i.val = start + (i.val - period) + period := by omega
      simpa only [blockLength] using (congrArg word position).trans ((repeats _).trans earlier)
  have empty : ∀ i : Fin ([] : List α).length, word (start + i.val) = ([] : List α).get i :=
    fun i => Fin.elim0 i
  have seven := step (step (step (step (step (step (step empty))))))
  have factor : Factor word (block ++ block ++ block ++ block ++ block ++ block ++ block) :=
    by
      have shape : block ++ block ++ block ++ block ++ block ++ block ++ block =
          block ++ (block ++ (block ++ (block ++ (block ++ (block ++ (block ++ [])))))) := by
        simp only [List.append_nil, List.append_assoc]
      rw [shape]
      exact ⟨start, seven⟩
  exact ⟨block, block, block, block, nonempty, nonempty, nonempty, nonempty, factor, factor⟩

def BoundedFactor (word : InfiniteWord α) (bound : Nat) (fragment : List α) : Prop :=
  ∃ start : Nat, start + fragment.length ≤ bound ∧
    ∀ i : Fin fragment.length, word (start + i.val) = fragment.get i

def AvoidsUpTo (word : InfiniteWord α) (bound : Nat) : Prop :=
  ¬ ∃ a b c d : List α, a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
    BoundedFactor word bound (a ++ b ++ c ++ d ++ a ++ d ++ c) ∧
    BoundedFactor word bound (c ++ d ++ a ++ d ++ c ++ b ++ a)

theorem avoids_iff_avoidsUpTo (word : InfiniteWord α) :
    Avoids word ↔ ∀ bound, AvoidsUpTo word bound := by
  constructor
  · rintro avoids bound ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, _, first⟩, ⟨j, _, second⟩⟩
    exact avoids ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, first⟩, ⟨j, second⟩⟩
  · rintro finite ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, first⟩, ⟨j, second⟩⟩
    refine finite (max (i + (a ++ b ++ c ++ d ++ a ++ d ++ c).length)
      (j + (c ++ d ++ a ++ d ++ c ++ b ++ a).length))
      ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, ?_, first⟩, ⟨j, ?_, second⟩⟩
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

private abbrev BinaryWord := InfiniteWord (Fin 2)

private def Agrees (bound : Nat) (word other : BinaryWord) : Prop :=
  ∀ i, i < bound → word i = other i

private def Viable (bound : Nat) (word : BinaryWord) : Prop :=
  ∀ length, ∃ other : BinaryWord, Agrees bound word other ∧ AvoidsUpTo other length

private theorem avoidsUpTo_mono {word : InfiniteWord α} {m n : Nat} (le : m ≤ n)
    (good : AvoidsUpTo word n) : AvoidsUpTo word m := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, left, first⟩, ⟨j, right, second⟩⟩
  exact good ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, Nat.le_trans left le, first⟩,
    ⟨j, Nat.le_trans right le, second⟩⟩

private theorem viable_step {n : Nat} {word : BinaryWord} (viable : Viable n word) :
    ∃ other : BinaryWord, Agrees n word other ∧ Viable (n + 1) other := by
  classical
  let extend (symbol : Fin 2) : BinaryWord := fun i => if i = n then symbol else word i
  have old (symbol : Fin 2) : Agrees n word (extend symbol) := by
    intro i hi
    simp [extend, show i ≠ n by omega]
  apply Classical.byContradiction
  intro noStep
  have fails (symbol : Fin 2) :
      ∃ length, ∀ other : BinaryWord,
        Agrees (n + 1) (extend symbol) other → ¬ AvoidsUpTo other length := by
    have notViable : ¬ Viable (n + 1) (extend symbol) :=
      fun extension => noStep ⟨extend symbol, old symbol, extension⟩
    simpa only [Viable, Classical.not_forall, not_exists, not_and] using notViable
  obtain ⟨zeroLength, zeroFails⟩ := fails 0
  obtain ⟨oneLength, oneFails⟩ := fails 1
  obtain ⟨other, agrees, good⟩ := viable (max zeroLength oneLength)
  have agreement : Agrees (n + 1) (extend (other n)) other := by
    intro i hi
    by_cases equal : i = n
    · subst i
      simp [extend]
    · simpa [extend, equal] using agrees i (by omega)
  have cases : other n = 0 ∨ other n = 1 := by omega
  rcases cases with zero | one
  · rw [zero] at agreement
    exact zeroFails other agreement (avoidsUpTo_mono (Nat.le_max_left _ _) good)
  · rw [one] at agreement
    exact oneFails other agreement (avoidsUpTo_mono (Nat.le_max_right _ _) good)

private theorem avoidsUpTo_of_agrees {length : Nat} {word other : BinaryWord}
    (agreement : Agrees length word other) (good : AvoidsUpTo word length) :
    AvoidsUpTo other length := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, left, first⟩, ⟨j, right, second⟩⟩
  refine good ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, left, ?_⟩, ⟨j, right, ?_⟩⟩
  · intro index
    exact (agreement _ (by have := index.isLt; omega)).trans (first index)
  · intro index
    exact (agreement _ (by have := index.isLt; omega)).trans (second index)

/-- Arbitrarily long finite avoiding prefixes exist exactly when there is an
infinite binary avoiding word. The finite prefixes may be chosen independently. -/
theorem binaryAvoidable_iff_finite :
    BinaryAvoidable ↔ ∀ length, ∃ word : InfiniteWord (Fin 2), AvoidsUpTo word length := by
  classical
  constructor
  · rintro ⟨word, avoids⟩ length
    exact ⟨word, (avoids_iff_avoidsUpTo word).mp avoids length⟩
  · intro finite
    have initial : Viable 0 (fun _ => 0) := by
      intro length
      obtain ⟨word, good⟩ := finite length
      exact ⟨word, fun _ impossible => (Nat.not_lt_zero _ impossible).elim, good⟩
    let chain (n : Nat) : {word : BinaryWord // Viable n word} :=
      Nat.rec ⟨fun _ => 0, initial⟩
        (fun _ prev => ⟨Classical.choose (viable_step prev.property),
          (Classical.choose_spec (viable_step prev.property)).2⟩) n
    have step (n : Nat) : Agrees n (chain n).val (chain (n + 1)).val :=
      (Classical.choose_spec (viable_step (chain n).property)).1
    have stable (i n : Nat) (hi : i < n) :
        (chain (i + 1)).val i = (chain n).val i := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases first : i = n
        · subst n
          rfl
        · exact (ih (by omega)).trans (step n i (by omega))
    let limit : BinaryWord := fun i => (chain (i + 1)).val i
    refine ⟨limit, (avoids_iff_avoidsUpTo limit).mpr ?_⟩
    intro length
    obtain ⟨word, agrees, good⟩ := (chain length).property length
    exact avoidsUpTo_of_agrees
      (fun i hi => (agrees i hi).symm.trans (stable i length hi).symm) good

def extendFinite {length : Nat} (word : Fin length → Fin 2) : InfiniteWord (Fin 2) :=
  fun i => if bound : i < length then word ⟨i, bound⟩ else 0

/-- Equivalent compactness statement using finite words with exactly the given length. -/
theorem binaryAvoidable_iff_finiteWords :
    BinaryAvoidable ↔ ∀ length, ∃ word : Fin length → Fin 2,
      AvoidsUpTo (extendFinite word) length := by
  rw [binaryAvoidable_iff_finite]
  constructor
  · intro finite length
    obtain ⟨word, good⟩ := finite length
    refine ⟨fun i => word i.val, avoidsUpTo_of_agrees ?_ good⟩
    intro i hi
    simp [extendFinite, hi]
  · intro finite length
    obtain ⟨word, good⟩ := finite length
    exact ⟨extendFinite word, good⟩

def narayanaIterate : Nat → List (Fin 3)
  | 0 => [0]
  | n + 1 => (narayanaIterate n).flatMap fun letter =>
      if letter = 0 then [0, 1] else if letter = 1 then [2] else [0]

/-- The eighth iterate already contains both fragments with one substitution. -/
theorem occurs_of_narayanaIterate {word : InfiniteWord (Fin 3)}
    (contains : Factor word (narayanaIterate 8)) : Occurs word := by
  obtain ⟨start, agrees⟩ := contains
  have inside (fragment : List (Fin 3)) (offset : Nat)
      (bound : offset + fragment.length ≤ (narayanaIterate 8).length)
      (same : ∀ i : Fin fragment.length,
        (narayanaIterate 8).get ⟨offset + i.val, by have := i.isLt; omega⟩ = fragment.get i) :
      Factor word fragment := by
    refine ⟨start + offset, ?_⟩
    intro i
    exact (by simpa only [Nat.add_assoc] using
      (agrees ⟨offset + i.val, by have := i.isLt; omega⟩).trans (same i))
  refine ⟨[0], [1, 0, 1, 2], [0], [1, 2, 0], by decide, by decide, by decide, by decide,
    inside _ 4 (by decide) (by decide), inside _ 9 (by decide) (by decide)⟩

#print axioms occurs_iff_shared_middle
#print axioms occurs_of_split_cube
#print axioms occurs_of_three_plus_period
#print axioms occurs_of_eventuallyPeriodic
#print axioms binaryAvoidable_iff_finiteWords
#print axioms occurs_of_narayanaIterate

end FormulaAvoidability
