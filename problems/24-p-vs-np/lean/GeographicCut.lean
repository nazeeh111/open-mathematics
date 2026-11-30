import Std

namespace GeographicCut

private theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup) (hsub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx' := List.nodup_cons.mp hx
    have hmem : x ∈ ys := hsub (by simp)
    have hsub' : xs ⊆ ys.erase x := by
      intro a ha
      exact (hy.mem_erase_iff).mpr
        ⟨fun heq => hx'.1 (heq ▸ ha), hsub (List.mem_cons_of_mem x ha)⟩
    have hlength := ih (ys.erase x) hx'.2 (hy.erase x) hsub'
    rw [List.length_erase_of_mem hmem] at hlength
    have hpos : 0 < ys.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

private theorem enumerated_fin_card_le {m n : Nat} (f : Fin m → Fin n)
    (hf : ∀ ⦃a b⦄, f a = f b → a = b) : m ≤ n := by
  have rangeNodup (length : Nat) : (List.finRange length).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij heq
    have hval := congrArg Fin.val heq
    simp only [List.getElem_finRange] at hval
    change i = j at hval
    omega
  have fm : ((List.finRange m).map f).Nodup :=
    (rangeNodup m).map f (fun _ _ hne heq => hne (hf heq))
  have hsub : (List.finRange m).map f ⊆ List.finRange n := by
    intro x _
    exact List.mem_ofFn.mpr ⟨x, rfl⟩
  simpa using length_le_of_nodup_subset _ _ fm (rangeNodup n) hsub

/-- A binary expansion with the least significant bit first. -/
private def bits : (s : Nat) → Fin (2 ^ s) → Fin s → Bool
  | 0, _, i => Fin.elim0 i
  | s + 1, x, i => Fin.cases (x.val % 2 == 1)
      (bits s ⟨x.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr
        (by exact x.isLt)⟩) i

private theorem bits_injective (s : Nat) : ∀ ⦃a b⦄, bits s a = bits s b → a = b := by
  induction s with
  | zero =>
    intro a b _
    apply Fin.ext
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    omega
  | succ s ih =>
    intro a b heq
    have hbit := congrFun heq 0
    simp only [bits, Fin.cases_zero] at hbit
    have htail := congrArg (fun word : Fin (s + 1) → Bool => fun i : Fin s => word i.succ) heq
    simp only [bits, Fin.cases_succ] at htail
    have hdiv := congrArg Fin.val (ih htail)
    have ha := Nat.mod_add_div a.val 2
    have hb := Nat.mod_add_div b.val 2
    apply Fin.ext
    by_cases hamod : a.val % 2 = 1 <;> by_cases hbmod : b.val % 2 = 1 <;>
      simp_all <;> omega

/-- Every cut word can vary independently. Each selected target only sees its
    fixed red-side reading and the shared hint. This produces 2^s distinct
    attainable hints, one for each ordinal encoding a binary cut word. -/
theorem distinct_attainable_hints {s : Nat} {View Hint : Type}
    (read : Fin s → View) (hint : (Fin s → Bool) → Hint)
    (decode : Fin s → View → Hint → Bool)
    (exactRecovery : ∀ word i, decode i (read i) (hint word) = word i) :
    ∃ labels : Fin (2 ^ s) → Hint,
      (∀ x, ∃ word, labels x = hint word) ∧
      (∀ ⦃x y⦄, labels x = labels y → x = y) := by
  refine ⟨fun x => hint (bits s x), fun x => ⟨bits s x, rfl⟩, ?_⟩
  intro a b heq
  change hint (bits s a) = hint (bits s b) at heq
  apply bits_injective s
  funext i
  rw [← exactRecovery (bits s a) i, ← exactRecovery (bits s b) i, heq]

theorem hint_range_lower_bound {s h : Nat} {View : Type}
    (read : Fin s → View) (hint : (Fin s → Bool) → Fin h)
    (decode : Fin s → View → Fin h → Bool)
    (exactRecovery : ∀ word i, decode i (read i) (hint word) = word i) :
    2 ^ s ≤ h := by
  obtain ⟨labels, _, distinct⟩ := distinct_attainable_hints read hint decode exactRecovery
  exact enumerated_fin_card_le labels distinct

/-- When the range has at most the capacity of b bits, b is at least the size
    of the selected cut. -/
theorem hint_bit_budget {s h b : Nat} {View : Type}
    (read : Fin s → View) (hint : (Fin s → Bool) → Fin h)
    (decode : Fin s → View → Fin h → Bool)
    (exactRecovery : ∀ word i, decode i (read i) (hint word) = word i)
    (capacity : h ≤ 2 ^ b) : s ≤ b :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    (Nat.le_trans (hint_range_lower_bound read hint decode exactRecovery) capacity)

-- The one-target cut cannot be decoded with a single fixed hint.
example (hint : (Fin 1 → Bool) → Fin 1) (decode : Fin 1 → Unit → Fin 1 → Bool) :
    ¬ (∀ word i, decode i () (hint word) = word i) := by
  intro exactRecovery
  have bound := hint_range_lower_bound (fun _ => ()) hint decode exactRecovery
  omega

/-- A vertex bit says whether the vertex is pinned to false. The edge clauses
require a true endpoint on every edge. -/
theorem pinned_sat_iff {V : Type} (edge : V → V → Prop) (pin : V → Bool) :
    (∃ x : V → Bool, (∀ v, pin v = true → x v = false) ∧
      ∀ u v, edge u v → x u = true ∨ x v = true) ↔
    ∀ u v, edge u v → pin u = false ∨ pin v = false := by
  constructor
  · rintro ⟨x, fixed, cover⟩ u v huv
    have free (i : V) (hi : x i = true) : pin i = false := by
      cases hp : pin i with
      | false => rfl
      | true => simp [fixed i hp] at hi
    exact (cover u v huv).imp (free u) (free v)
  · intro independent
    refine ⟨fun i => !(pin i), ?_, ?_⟩
    · intro i hi
      simp [hi]
    · intro u v huv
      rcases independent u v huv with hu | hv
      · exact Or.inl (by simp [hu])
      · exact Or.inr (by simp [hv])

end GeographicCut

#print axioms GeographicCut.distinct_attainable_hints
#print axioms GeographicCut.hint_range_lower_bound
#print axioms GeographicCut.hint_bit_budget

#print axioms GeographicCut.pinned_sat_iff
