import Std

namespace ThreeOwners

/-- Successive entries have distinct owners. -/
def AdjacentDistinct : List (Fin 3) → Prop
  | a :: b :: rest => a ≠ b ∧ AdjacentDistinct (b :: rest)
  | _ => True

/-- A cyclic owner list is compressed if consecutive runs have distinct owners,
including across the cut. A constant circle is represented by one entry. -/
def CyclicallyCompressed (owners : List (Fin 3)) : Prop :=
  AdjacentDistinct owners ∧
    (1 < owners.length → owners.head? ≠ owners.getLast?)

/-- Alternation across four positions in increasing order from the cut. -/
def HasAlternation (owners : List (Fin 3)) : Prop :=
  ∃ a b : Fin 3, a ≠ b ∧ [a, b, a, b].Sublist owners

private def detectsAlternation (owners : List (Fin 3)) : Bool :=
  (List.finRange 3).any fun a =>
    (List.finRange 3).any fun b => decide (a ≠ b) && [a, b, a, b].isSublist owners

private theorem isSublist_sound {pattern owners : List (Fin 3)}
    (h : pattern.isSublist owners = true) : pattern.Sublist owners := by
  induction owners generalizing pattern with
  | nil =>
    cases pattern with
    | nil => exact .slnil
    | cons a rest => contradiction
  | cons b owners ih =>
    cases pattern with
    | nil => exact List.nil_sublist _
    | cons a pattern =>
      rw [List.isSublist] at h
      split at h
      · rename_i hab
        have hab' : a = b := eq_of_beq hab
        subst b
        exact .cons₂ a (ih h)
      · exact .cons b (ih h)

private theorem detectsAlternation_sound {owners : List (Fin 3)}
    (h : detectsAlternation owners = true) : HasAlternation owners := by
  unfold detectsAlternation at h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hab, hsub⟩ := hb
  exact ⟨a, b, of_decide_eq_true hab, isSublist_sound hsub⟩

private theorem five_positions :
    ∀ a b c d e : Fin 3,
      a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
        detectsAlternation [a, b, c, d, e] = true := by
  decide +kernel

private theorem six_positions :
    ∀ a b c d e f : Fin 3,
      (a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ f) →
        detectsAlternation [a, b, c, d, e, f] = true := by
  decide +kernel

private theorem alternation_of_length_ge_five
    {owners : List (Fin 3)} (hcompressed : CyclicallyCompressed owners)
    (hlength : 5 ≤ owners.length) : HasAlternation owners := by
  rcases owners with _ | ⟨a, owners⟩
  · simp at hlength
  rcases owners with _ | ⟨b, owners⟩
  · simp at hlength
  rcases owners with _ | ⟨c, owners⟩
  · simp at hlength
  rcases owners with _ | ⟨d, owners⟩
  · simp at hlength
  rcases owners with _ | ⟨e, owners⟩
  · simp at hlength
  rcases owners with _ | ⟨f, rest⟩
  · obtain ⟨⟨hab, hbc, hcd, hde, _⟩, hend⟩ := hcompressed
    have hae : a ≠ e := by simpa using hend (by simp)
    exact detectsAlternation_sound (five_positions a b c d e hab hbc hcd hde (Ne.symm hae))
  · obtain ⟨⟨hab, hbc, hcd, hde, hef, _⟩, _⟩ := hcompressed
    obtain ⟨x, y, hxy, hsub⟩ :=
      detectsAlternation_sound (six_positions a b c d e f ⟨hab, hbc, hcd, hde, hef⟩)
    exact ⟨x, y, hxy, hsub.trans (List.sublist_append_left [a, b, c, d, e, f] rest)⟩

/-- A cut of a cyclically compressed three-owner word with no alternation has
at most four entries. Avoidance at this single cut suffices for the bound. -/
theorem compressed_length_le_four {owners : List (Fin 3)}
    (hcompressed : CyclicallyCompressed owners)
    (havoids : ¬ HasAlternation owners) : owners.length ≤ 4 := by
  exact Nat.le_of_not_gt fun hlength => havoids (alternation_of_length_ge_five hcompressed hlength)

/-- Count adjacent changes in the linear list. -/
def adjacentChanges : List (Fin 3) → Nat
  | a :: b :: rest => (if a = b then 0 else 1) + adjacentChanges (b :: rest)
  | _ => 0

/-- Count changes along the list and then across its closing edge. -/
def cyclicChanges (owners : List (Fin 3)) : Nat :=
  adjacentChanges owners + (if owners.head? = owners.getLast? then 0 else 1)

private theorem adjacent_changes_eq_length_sub_one {owners : List (Fin 3)}
    (h : AdjacentDistinct owners) : adjacentChanges owners = owners.length - 1 := by
  match owners with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    obtain ⟨hab, hrest⟩ := h
    rw [adjacentChanges, if_neg hab, adjacent_changes_eq_length_sub_one hrest]
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact Nat.add_comm _ _

theorem cyclic_changes_le_four {owners : List (Fin 3)}
    (hcompressed : CyclicallyCompressed owners)
    (havoids : ¬ HasAlternation owners) : cyclicChanges owners ≤ 4 := by
  have hlength := compressed_length_le_four hcompressed havoids
  unfold cyclicChanges
  rw [adjacent_changes_eq_length_sub_one hcompressed.1]
  split
  · exact Nat.le_trans (Nat.sub_le _ _) hlength
  · cases owners with
    | nil => decide
    | cons a rest =>
      rw [List.length_cons, Nat.add_sub_cancel]
      exact hlength

/-- The corner budget and the three discard budgets give the surviving
patch count. Each nonmonochromatic good rim consumes at least two corners. -/
theorem protected_patches_lower_bound
    (m n lowDegree corners nonmonochromatic split owner contrary remaining : Nat)
    (hn : n = 3 * m - 4) (hlow : lowDegree = 2 * m - 4)
    (hcorners : corners ≤ 4 * n - lowDegree)
    (hnonmono : 2 * nonmonochromatic ≤ corners)
    (hsplit : split ≤ 6) (howner : owner ≤ 3) (hcontrary : contrary ≤ 6)
    (hfaces : 2 * n - 4 ≤ nonmonochromatic + split + owner + contrary + remaining) :
    m - 21 ≤ remaining := by
  omega

/-- With h missed cells, the boundary charges and the extra complement
components increase the two discard budgets by at most 3h each. -/
theorem path_cover_tradeoff
    (m n lowDegree corners nonmono split touched contrary intact h paths : Nat)
    (hn : n = 3*m-4) (hlow : lowDegree = 2*m-4)
    (hc : corners ≤ 4*n-lowDegree) (hnm : 2*nonmono ≤ corners)
    (hs : split ≤ 6+3*h) (ht : touched ≤ 3) (hq : contrary ≤ 6+3*h)
    (hf : 2*n-4 ≤ nonmono+split+touched+contrary+intact)
    (he : intact ≤ 2*paths) : m-21 ≤ 2*paths+6*h := by
  omega

#print axioms path_cover_tradeoff
#print axioms compressed_length_le_four
#print axioms cyclic_changes_le_four
#print axioms protected_patches_lower_bound

end ThreeOwners
