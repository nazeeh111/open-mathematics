import MorphicLimit

/-!
Moving a common first or last letter of A and C across both neighbouring
variables shortens both fragments. In a minimal occurrence, either A or C
is a single letter, or B and D have the same two crossed extensions with
different letters on both sides.
-/

namespace FormulaAvoidability.Reduction

structure Witness (w a b c d : List α) : Prop where
  a_ne : a ≠ []
  b_ne : b ≠ []
  c_ne : c ≠ []
  d_ne : d ≠ []
  left : a ++ b ++ c ++ d ++ a ++ d ++ c <:+: w
  right : c ++ d ++ a ++ d ++ c ++ b ++ a <:+: w

variable {w a b c d : List α}

def DistinctEnds (a c : List α) : Prop :=
  a.head? ≠ c.head? ∧ a.getLast? ≠ c.getLast?

def Normal (a c : List α) : Prop :=
  a.length = 1 ∨ c.length = 1 ∨ DistinctEnds a c

private theorem snoc_of_ne_nil {s : List α} (h : s ≠ []) : ∃ t y, s = t ++ [y] := by
  have nh : s.reverse ≠ [] := by simpa using h
  obtain ⟨y, t, e⟩ := List.exists_cons_of_ne_nil nh
  exact ⟨t.reverse, y, by simpa using congrArg List.reverse e⟩

private theorem snoc_ne_nil {t : List α} {x : α} : t ++ [x] ≠ [] := by simp

private theorem remove_first {t : List α} {x : α} (occ : x :: t <:+: w) : t <:+: w :=
  (List.suffix_cons x t).isInfix.trans occ

private theorem remove_last {t : List α} {x : α} (occ : t ++ [x] <:+: w) : t <:+: w :=
  (List.prefix_append t [x]).isInfix.trans occ

theorem move_first (x : α) (occ : Witness w (x :: a) b (x :: c) d)
    (ha : a ≠ []) (hc : c ≠ []) : Witness w a (b ++ [x]) c (d ++ [x]) := by
  refine ⟨ha, snoc_ne_nil, hc, snoc_ne_nil, ?_, ?_⟩
  · apply remove_first (x := x)
    simpa only [List.append_assoc, List.singleton_append, List.cons_append] using occ.left
  · apply remove_first (x := x)
    simpa only [List.append_assoc, List.singleton_append, List.cons_append] using occ.right

theorem move_last (x : α) (occ : Witness w (a ++ [x]) b (c ++ [x]) d)
    (ha : a ≠ []) (hc : c ≠ []) : Witness w a (x :: b) c (x :: d) := by
  refine ⟨ha, List.cons_ne_nil _ _, hc, List.cons_ne_nil _ _, ?_, ?_⟩
  · apply remove_last (x := x)
    simpa only [List.append_assoc, List.singleton_append, List.cons_append] using occ.left
  · apply remove_last (x := x)
    simpa only [List.append_assoc, List.singleton_append, List.cons_append] using occ.right

private theorem shorter (occ : Witness w a b c d) (bad : ¬ Normal a c) :
    ∃ a' b' c' d', Witness w a' b' c' d' ∧ a'.length < a.length := by
  have ha : a.length ≠ 1 := fun h => bad (.inl h)
  have hc : c.length ≠ 1 := fun h => bad (.inr (.inl h))
  by_cases first : a.head? = c.head?
  · obtain ⟨x, s, ea⟩ := List.exists_cons_of_ne_nil occ.a_ne
    obtain ⟨y, t, ec⟩ := List.exists_cons_of_ne_nil occ.c_ne
    subst a c
    have eq : x = y := by simpa using first
    subst y
    have hs : s ≠ [] := by intro e; simp [e] at ha
    have ht : t ≠ [] := by intro e; simp [e] at hc
    exact ⟨_, _, _, _, move_first x occ hs ht, by simp⟩
  have last : a.getLast? = c.getLast? := by
    apply Classical.byContradiction
    intro ne
    exact bad (.inr (.inr ⟨first, ne⟩))
  obtain ⟨s, x, ea⟩ := snoc_of_ne_nil occ.a_ne
  obtain ⟨t, y, ec⟩ := snoc_of_ne_nil occ.c_ne
  subst a c
  have eq : x = y := by simpa using last
  subst y
  have hs : s ≠ [] := by intro e; simp [e] at ha
  have ht : t ≠ [] := by intro e; simp [e] at hc
  exact ⟨_, _, _, _, move_last x occ hs ht, by simp⟩

theorem normalize (occ : Witness w a b c d) :
    ∃ a' b' c' d', Witness w a' b' c' d' ∧ Normal a' c' := by
  generalize sizeEq : a.length = n
  induction n using Nat.strongRecOn generalizing a b c d with
  | ind n ih =>
    by_cases h : Normal a c
    · exact ⟨a, b, c, d, occ, h⟩
    obtain ⟨a', b', c', d', child, less⟩ := shorter occ h
    exact ih a'.length (by omega) child rfl

/-- The same contexts surround each entire bridge. This keeps the two
endpoint requirements simultaneous with the full fragments. -/
def Cross (w a c u : List α) : Prop :=
  a ++ u ++ c <:+: w ∧ c ++ u ++ a <:+: w

theorem Witness.cross_b (occ : Witness w a b c d) : Cross w a c b := by
  constructor
  · refine List.IsInfix.trans ?_ occ.left
    exact ⟨[], d ++ a ++ d ++ c, by simp [List.append_assoc]⟩
  · refine List.IsInfix.trans ?_ occ.right
    exact ⟨c ++ d ++ a ++ d, [], by simp [List.append_assoc]⟩

theorem Witness.cross_d (occ : Witness w a b c d) : Cross w a c d := by
  constructor
  · refine List.IsInfix.trans ?_ occ.left
    exact ⟨a ++ b ++ c ++ d, [], by simp [List.append_assoc]⟩
  · refine List.IsInfix.trans ?_ occ.right
    exact ⟨[], d ++ c ++ b ++ a, by simp [List.append_assoc]⟩

def Extension (w : List α) (p q r s : α) (u : List α) : Prop :=
  [p] ++ u ++ [q] <:+: w ∧ [r] ++ u ++ [s] <:+: w

private theorem extract {u : List α} {p q r s : α}
    (h : Cross w a c u) (hp : a.getLast? = some p) (hq : c.head? = some q)
    (hr : c.getLast? = some r) (hs : a.head? = some s) : Extension w p q r s u := by
  have crop {x y : List α} {i j : α} (infixProof : x ++ u ++ y <:+: w)
      (stop : x.getLast? = some i) (start : y.head? = some j) :
      [i] ++ u ++ [j] <:+: w := by
    obtain ⟨l, z, e⟩ := snoc_of_ne_nil (show x ≠ [] by intro e; simp [e] at stop)
    subst x
    have eq : z = i := by simpa using stop
    subst z
    cases y with
    | nil => simp at start
    | cons v t =>
      have eq : v = j := by simpa using start
      subst v
      refine List.IsInfix.trans ?_ infixProof
      exact ⟨l, t, by simp [List.append_assoc]⟩
  exact ⟨crop h.1 hp hq, crop h.2 hr hs⟩

theorem Witness.distinguished (occ : Witness w a b c d) (different : DistinctEnds a c) :
    ∃ p q r s, p ≠ r ∧ q ≠ s ∧
      a.getLast? = some p ∧ c.head? = some q ∧ c.getLast? = some r ∧ a.head? = some s ∧
      Extension w p q r s b ∧ Extension w p q r s d := by
  obtain ⟨x, p, hx⟩ := snoc_of_ne_nil occ.a_ne
  obtain ⟨q, y, hy⟩ := List.exists_cons_of_ne_nil occ.c_ne
  obtain ⟨z, r, hz⟩ := snoc_of_ne_nil occ.c_ne
  obtain ⟨s, v, hv⟩ := List.exists_cons_of_ne_nil occ.a_ne
  have hp : a.getLast? = some p := by simp [hx]
  have hq : c.head? = some q := by simp [hy]
  have hr : c.getLast? = some r := by simp [hz]
  have hs : a.head? = some s := by simp [hv]
  refine ⟨p, q, r, s, ?_, ?_, hp, hq, hr, hs,
    extract occ.cross_b hp hq hr hs, extract occ.cross_d hp hq hr hs⟩
  · intro same
    exact different.2 (hp.trans (by rw [same, hr]))
  · intro same
    exact different.1 (hs.trans (by rw [← same, hq]))

theorem finite_iff_normal :
    PrefixPresentation.FiniteOccurs w ↔ ∃ a b c d, Witness w a b c d ∧ Normal a c := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h, g⟩
    exact normalize (show Witness w a b c d from ⟨ha, hb, hc, hd, h, g⟩)
  · rintro ⟨a, b, c, d, occ, _⟩
    exact ⟨a, b, c, d, occ.a_ne, occ.b_ne, occ.c_ne, occ.d_ne, occ.left, occ.right⟩

theorem limit_iff_normal (P : PrefixPresentation α) :
    Occurs P.limit ↔ ∃ n a b c d, Witness (P.stage n) a b c d ∧ Normal a c := by
  rw [P.occurs_limit_iff_stage]
  exact exists_congr fun _ => finite_iff_normal

#print axioms limit_iff_normal
#print axioms Witness.distinguished

end FormulaAvoidability.Reduction
