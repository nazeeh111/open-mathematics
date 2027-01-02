import Direct.SectionTransferChain

/-!
# Changes of a block computed from increasing bits

Each entry of the raw block may be any fixed function of `|L|` increasing
Boolean readings. In particular a test discarding a tuple of readings
outside an allowed set can be part of that function. Along the ordered
component path, each reading changes at most once.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {A V I K L : Type} [LinearOrder A] {C : A → Type} [∀ a, Preorder (C a)]

private theorem endpoints {x y : Bool} (le : x ≤ y) (diff : x ≠ y) :
    x = false ∧ y = true := by
  cases x <;> cases y <;> simp_all
  exact (by decide : ¬ true ≤ false) le

private theorem bit_once (s : Finset A) {l r : Point C} (ord : l ≤ r)
    {f : Point C → Bool} (mono : Monotone f) :
    #(s.filter fun a => f (prior l r a) ≠ f (through l r a)) ≤ 1 := by
  have same (a : A) : prior l r a ≤ through l r a := by
    intro d
    by_cases h : d < a
    · simp [prior, through, h, h.le]
    · simp only [prior, through, if_neg h]
      split
      · exact ord d
      · exact le_rfl
  have cross {a b : A} (h : a < b) : through l r a ≤ prior l r b := by
    intro d
    by_cases hd : d ≤ a
    · simp [prior, through, hd, hd.trans_lt h]
    · simp only [prior, through, if_neg hd]
      split
      · exact ord d
      · exact le_rfl
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨al, ar⟩ := endpoints (mono (same a)) (mem_filter.mp ha).2
  obtain ⟨bl, br⟩ := endpoints (mono (same b)) (mem_filter.mp hb).2
  rcases lt_trichotomy a b with h | h | h
  · have impossible := mono (cross h)
    rw [ar, bl] at impossible
    exact False.elim ((by decide : ¬ true ≤ false) impossible)
  · exact h
  · have impossible := mono (cross h)
    rw [br, al] at impossible
    exact False.elim ((by decide : ¬ true ≤ false) impossible)

variable [∀ a, OrderBot (C a)]

/-- Both the increasing readings and their decoding may depend on the
entry and on positions outside the components. -/
theorem BoundedChanges.of_reads [Fintype L] {G : Point C × V → Matrix I K ℚ}
    (read : I → K → V → L → Point C → Bool) (decode : I → K → V → (L → Bool) → ℚ)
    (mono : ∀ i j v t, Monotone (read i j v t))
    (compute : ∀ x v i j, G (x, v) i j = decode i j v (fun t => read i j v t x)) :
    BoundedChanges G (fun _ => ⊥) (Fintype.card L) := by
  intro s x w v i j
  let l := write s x (fun _ => ⊥)
  let r := write s x w
  have ord : l ≤ r := by
    intro d
    by_cases h : d ∈ s <;> simp [l, r, write, h]
  let hit (t : L) := s.filter fun a =>
    read i j v t (prior l r a) ≠ read i j v t (through l r a)
  have card : #(univ.biUnion hit) ≤ Fintype.card L := by
    simpa only [card_univ, Nat.mul_one] using
      card_biUnion_le_card_mul univ hit 1 (fun t _ => bit_once s ord (mono i j v t))
  refine le_trans (card_le_card ?_) card
  intro a ha
  obtain ⟨mem, diff⟩ := mem_filter.mp ha
  by_contra miss
  apply diff
  rw [compute, compute]
  apply congrArg (decode i j v)
  funext t
  by_contra ne
  exact miss (mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem, ne⟩⟩)

end Direct.Section.Transfer
