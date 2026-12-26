import Monotone.Lifts

/-! Assign an input to a cherry below its final split. Cores of paths
assigned to the same cherry are ordered by inclusion. -/
namespace CubeTree.Tree

variable {I : Type}

def cherries : Tree I → ℕ
| .leaf _ => 0
| .ask _ a b => max 1 (a.cherries + b.cherries)

def ticket (x : I → Bool) : Tree I → ℕ
| .leaf _ => 0
| .ask i a b =>
    if x i then if b.cherries = 0 then 0 else a.cherries + b.ticket x
    else a.ticket x

def prependCore (c : ℕ) (keep : Prop) [Decidable keep] (i : I) (s : Set I) : Set I :=
  if c = 0 then ∅ else if keep then insert i s else s

def core (z : Bool) (x : I → Bool) : Tree I → Set I
| .leaf _ => ∅
| .ask i a b =>
    if x i then prependCore b.cherries (x i = z) i (b.core z x)
    else prependCore a.cherries (x i = z) i (a.core z x)

theorem ticket_lt (t : Tree I) (x : I → Bool) :
    t.ticket x < max 1 t.cherries := by
  induction t with
  | leaf => simp [ticket]
  | ask i a b la lb =>
    rw [cherries,ticket]
    split
    · split <;> omega
    · omega

lemma insert_comp (c : ℕ) (keep : Prop) [Decidable keep] (i : I) {s t : Set I}
    (h : s ⊆ t ∨ t ⊆ s) :
    prependCore c keep i s ⊆ prependCore c keep i t ∨
    prependCore c keep i t ⊆ prependCore c keep i s := by
  unfold prependCore
  split
  · exact Or.inl (Set.Subset.refl _)
  split
  · rcases h with h|h
    · exact Or.inl (Set.insert_subset_insert h)
    · exact Or.inr (Set.insert_subset_insert h)
  · exact h

theorem nested_core (t : Tree I) (z : Bool) (x y : I → Bool)
    (eq : t.ticket x = t.ticket y) :
    t.core z x ⊆ t.core z y ∨ t.core z y ⊆ t.core z x := by
  induction t with
  | leaf => exact Or.inl (Set.empty_subset _)
  | ask i a b left right =>
    have ax := a.ticket_lt x
    have ay := a.ticket_lt y
    rw [ticket,ticket] at eq
    rw [core,core]
    cases hx : x i <;> cases hy : y i <;>
      simp only [hx,hy,Bool.false_eq_true,ite_true,ite_false] at eq ⊢
    · exact insert_comp _ _ _ (left eq)
    · by_cases l : a.cherries = 0
      · simp [prependCore,l]
      by_cases r : b.cherries = 0
      · simp [prependCore,r]
      rw [if_neg r] at eq
      omega
    · by_cases l : a.cherries = 0
      · simp [prependCore,l]
      by_cases r : b.cherries = 0
      · simp [prependCore,r]
      rw [if_neg r] at eq
      omega
    · by_cases r : b.cherries = 0
      · simp [prependCore,r]
      rw [if_neg r,if_neg r] at eq
      exact insert_comp _ _ _ (right (Nat.add_left_cancel eq))

def Gap (x : I → Bool) (z : Bool) (r : I → Prop) (s : Set I) : Prop :=
  (∀ i ∈ s, x i = z) ∧
  (∀ i j, r i → r j → x i = z → x j = z → i ∉ s → j ∉ s → i = j)

lemma gap_step (t : Tree I) (z : Bool) (x : I → Bool) (a : I)
    (ih : Gap x z (fun i => t.reads x i) (t.core z x)) :
    Gap x z (fun i => i = a ∨ t.reads x i)
      (prependCore t.cherries (x a = z) a (t.core z x)) := by
  by_cases stop : t.cherries = 0
  · cases t with
    | leaf =>
      constructor
      · simp [prependCore,stop]
      · intro i j u v _ _ _ _
        exact (u.resolve_right (show ¬reads x i (.leaf _) from id)).trans
          (v.resolve_right (show ¬reads x j (.leaf _) from id)).symm
    | ask => simp [cherries] at stop
  unfold prependCore
  rw [if_neg stop]
  constructor
  · intro i hi
    split at hi
    · rename_i h
      rcases Set.mem_insert_iff.mp hi with e | m
      · exact e.symm ▸ h
      · exact ih.1 i m
    · exact ih.1 i hi
  · have keep (i : I) (ti : i = a ∨ t.reads x i) (ei : x i = z)
        (oi : i ∉ (if x a = z then insert a (t.core z x) else t.core z x)) :
        t.reads x i ∧ i ∉ t.core z x := by
      by_cases e : i = a
      · subst i
        simp [ei] at oi
      · refine ⟨ti.resolve_left e, ?_⟩
        split at oi
        · exact fun hi => oi (Set.mem_insert_of_mem _ hi)
        · exact oi
    intro i j ti tj ei ej oi oj
    obtain ⟨p,q⟩ := keep i ti ei oi
    obtain ⟨s,u⟩ := keep j tj ej oj
    exact ih.2 i j p s ei ej q u

theorem core_gap (t : Tree I) (z : Bool) (x : I → Bool) :
    Gap x z (fun i => t.reads x i) (t.core z x) := by
  induction t with
  | leaf => simp [Gap,core,reads]
  | ask a l r left right =>
    cases h : x a
    · simpa only [core,reads,h,Bool.false_eq_true,ite_false] using gap_step l z x a left
    · simpa only [core,reads,h,ite_true] using gap_step r z x a right

/-- A local signed constraint satisfied by the separating tree, whose
single favorable-bit deletions are constrained in the opposite direction. -/
def Witnessed [DecidableEq I] (t : Tree I) (z : Bool) (x : I → Bool) : Prop :=
  t.eval x = z ∧ ∀ i, x i = z → t.eval (toggle i x) ≠ z

theorem witnessed_cover [DecidableEq I] (t : Tree I) (z : Bool)
    (live : 0 < t.cherries) :
    ∃ (label : (I → Bool) → Fin t.cherries) (C : (I → Bool) → Set I),
    (∀ x y, label x = label y → C x ⊆ C y ∨ C y ⊆ C x) ∧
    ∀ x, t.Witnessed z x → (∀ i ∈ C x, x i = z) ∧
       ∀ i j, x i = z → x j = z → i ∉ C x → j ∉ C x → i = j := by
  let tag : (I → Bool) → Fin t.cherries := fun x =>
    ⟨t.ticket x, by simpa only [max_eq_right (show 1 ≤ t.cherries by omega)] using t.ticket_lt x⟩
  refine ⟨tag,fun x => t.core z x,fun x y h => t.nested_core z x y (congrArg Fin.val h),?_⟩
  intro x hx
  obtain ⟨sub,gap⟩ := t.core_gap z x
  have seen (i : I) (hi : x i = z) : t.reads x i := by
    refine Classical.byContradiction fun absent => ?_
    apply hx.2 i hi
    rw [← hx.1]
    symm
    apply t.unchanged
    intro j hj
    have ne : i ≠ j := by rintro rfl; exact absent hj
    simp only [toggle,ne,ite_false]
  exact ⟨sub,fun i j hi hj => gap i j (seen i hi) (seen j hj) hi hj⟩

end CubeTree.Tree
