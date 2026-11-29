import Lean

namespace Tangrams.Source

def Repeat {α : Type} (word : List α) (start distance size : Nat) : Prop :=
  start + distance + size ≤ word.length ∧
    ∀ k, k < size → word[start + k]? = word[start + distance + k]?

def Separated {α : Type} (word : List α) : Prop :=
  ∀ start distance size, 0 < distance → 0 < size →
    Repeat word start distance size → 10 * size ≤ distance

theorem repeat_prefix {α : Type} {pre tail : List α} {i d t : Nat}
    (hrepeat : Repeat (pre ++ tail) i d t) (hlen : i + d + t ≤ pre.length) :
    Repeat pre i d t := by
  refine ⟨hlen, ?_⟩
  intro j hj
  have ha : i + j < pre.length := by omega
  have hb : i + d + j < pre.length := by omega
  simpa [List.getElem?_append_left ha, List.getElem?_append_left hb] using
    hrepeat.2 j hj

theorem separated_prefix {α : Type} {pre tail : List α}
    (h : Separated (pre ++ tail)) : Separated pre := by
  intro i d t hd ht hr
  have ha : i + d + t ≤ (pre ++ tail).length := by
    simp only [List.length_append]
    exact Nat.le_trans hr.1 (Nat.le_add_right _ _)
  have hb : ∀ k, k < t → (pre ++ tail)[i + k]? = (pre ++ tail)[i + d + k]? := by
    intro k hk
    have hlen := hr.1
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hr.2 k hk
  exact h i d t hd ht ⟨ha, hb⟩

/-- A new repetition ends at the appended letter. Shortening it by one
leaves two copies in the good prefix, giving a ten-wide interval for the gap. -/
theorem failed_extension {α : Type} {pre : List α} {last : α}
    (hgood : Separated pre) (hbad : ¬ Separated (pre ++ [last])) :
    ∃ i d t, 0 < d ∧ 0 < t ∧ d < 10 * t ∧
      Repeat (pre ++ [last]) i d t ∧ i + d + t = (pre ++ [last]).length ∧
      10 * (t - 1) ≤ d := by
  classical
  obtain ⟨i, hi⟩ := Classical.not_forall.mp hbad
  obtain ⟨d, hd⟩ := Classical.not_forall.mp hi
  obtain ⟨t, ht⟩ := Classical.not_forall.mp hd
  have facts : 0 < d ∧ 0 < t ∧ Repeat (pre ++ [last]) i d t ∧ d < 10*t := by
    by_cases h₁ : 0 < d
    · by_cases h₂ : 0 < t
      · by_cases h₃ : Repeat (pre ++ [last]) i d t
        · exact ⟨h₁, h₂, h₃, Nat.lt_of_not_ge (fun h => ht (fun _ _ _ => h))⟩
        · exact False.elim (ht (fun _ _ h => False.elim (h₃ h)))
      · exact False.elim (ht (fun _ h _ => False.elim (h₂ h)))
    · exact False.elim (ht (fun h _ _ => False.elim (h₁ h)))
  obtain ⟨hdpos, htpos, hr, hdist⟩ := facts
  have hinside : ¬ i + d + t ≤ pre.length := by
    intro hlen
    have := hgood i d t hdpos htpos (repeat_prefix hr hlen)
    omega
  have hlength := hr.1
  have hlen : i + d + t = (pre ++ [last]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlength ⊢
    omega
  refine ⟨i, d, t, hdpos, htpos, hdist, hr, hlen, ?_⟩
  by_cases hsingleton : t = 1
  · omega
  have hshort : Repeat (pre ++ [last]) i d (t - 1) := by
    exact ⟨by omega, fun j hj => hr.2 j (by omega)⟩
  have hlen' : i + d + (t - 1) ≤ pre.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  exact hgood i d (t - 1) hdpos (by omega) (repeat_prefix hshort hlen')

def countBelow (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow a n + a n

/-- The counting recurrence forces at least a factor of four at each level. -/
theorem growth (a : Nat → Nat)
    (step : ∀ n, 8 * a n ≤ a (n + 1) + 10 * countBelow a n) :
    ∀ n, 4 * a n ≤ a (n + 1) := by
  have bounded : ∀ n, 3 * countBelow a n ≤ a n := by
    intro n
    induction n with
    | zero => simp [countBelow]
    | succ n ih =>
      have hs := step n
      simp only [countBelow]
      omega
  intro n
  have hb := bounded n
  have hs := step n
  omega

def Extendible {α : Type} (good : List α → Prop) (pre : List α) : Prop :=
  ∀ n, ∃ tail, n ≤ tail.length ∧ good (pre ++ tail)

theorem uniform_failure {α : Type} {good : List α → Prop} {pre alphabet : List α}
    (fail : ∀ a ∈ alphabet, ¬ Extendible good (pre ++ [a])) :
    ∃ bound, ∀ a ∈ alphabet, ∀ tail : List α,
      bound ≤ tail.length → ¬ good (pre ++ [a] ++ tail) := by
  classical
  induction alphabet with
  | nil => exact ⟨0, by simp⟩
  | cons a alphabet ih =>
    have fa : ¬ Extendible good (pre ++ [a]) := fail a (by simp)
    obtain ⟨depth, hd⟩ := Classical.not_forall.mp fa
    obtain ⟨bound, hb⟩ := ih (by intro b h; exact fail b (by simp [h]))
    refine ⟨max depth bound, ?_⟩
    intro b h tail hlen ht
    rcases List.mem_cons.mp h with rfl | hin
    · exact hd ⟨tail, by omega, ht⟩
    · exact hb b hin tail (by omega) ht

theorem extendible_child {α : Type} {good : List α → Prop} {pre alphabet : List α}
    (covers : ∀ a, a ∈ alphabet) (h : Extendible good pre) :
    ∃ a, Extendible good (pre ++ [a]) := by
  classical
  by_cases existsChild : ∃ a, Extendible good (pre ++ [a])
  · exact existsChild
  have fail : ∀ a ∈ alphabet, ¬ Extendible good (pre ++ [a]) := by
    intro a _ ha
    exact existsChild ⟨a, ha⟩
  obtain ⟨bound, hb⟩ := uniform_failure fail
  obtain ⟨tail, hl, hg⟩ := h (bound + 1)
  cases tail with
  | nil => simp at hl
  | cons a tail =>
    exact False.elim (hb a (covers a) tail (by simp at hl; omega)
      (by simpa [List.append_assoc] using hg))

noncomputable def chooseLetter {α : Type} {good : List α → Prop} {alphabet : List α}
    (covers : ∀ a, a ∈ alphabet) (pre : { w // Extendible good w }) : α :=
  Classical.choose (extendible_child covers pre.property)

noncomputable def frontier {α : Type} {good : List α → Prop} {alphabet : List α}
    (covers : ∀ a, a ∈ alphabet) (root : Extendible good []) :
    Nat → { w // Extendible good w }
  | 0 => ⟨[], root⟩
  | n + 1 =>
    let pre := frontier covers root n
    ⟨pre.val ++ [chooseLetter covers pre],
      Classical.choose_spec (extendible_child covers pre.property)⟩

/-- König’s lemma for a prefix-closed language over a finite alphabet. -/
theorem infinite_from_arbitrarily_long {α : Type} {good : List α → Prop}
    {alphabet : List α} (covers : ∀ a, a ∈ alphabet)
    (prefixClosed : ∀ pre tail, good (pre ++ tail) → good pre)
    (h : ∀ n, ∃ w : List α, n ≤ w.length ∧ good w) :
    ∃ word : Nat → α, ∀ n, good ((List.range n).map word) := by
  have root : Extendible good [] := by simpa [Extendible] using h
  let word := fun n => chooseLetter covers (frontier covers root n)
  refine ⟨word, ?_⟩
  have eqPrefix : ∀ n, (List.range n).map word = (frontier covers root n).val := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih, frontier, word]
  intro n
  rw [eqPrefix]
  obtain ⟨tail, _, hp⟩ := (frontier covers root n).property 0
  exact prefixClosed _ tail hp

#print axioms failed_extension
#print axioms growth
#print axioms infinite_from_arbitrarily_long

end Tangrams.Source
