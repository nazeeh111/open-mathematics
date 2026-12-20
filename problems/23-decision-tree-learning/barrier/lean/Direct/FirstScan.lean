import Direct.FirstPriority

/-! The positive scanner attains every cap on one and the same cube. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {n d i m h b : ℕ}

namespace Scan

/-- Decode the term at rank i. Use the empty term for padding. -/
def entry (n d i : ℕ) : Point n :=
  if h : ∃ S ∈ terms n d, place d S = i then h.choose else ∅

theorem entry_at {S : Point n} (valid : S.card ≤ d) :
    entry n d (place d S) = S := by
  have hs := (in_terms S (d := d)).mpr valid
  have ex : ∃ T ∈ terms n d, place d T = place d S := ⟨S,hs,rfl⟩
  rw [entry, dif_pos ex]
  exact place_inj ex.choose_spec.1 hs ex.choose_spec.2

theorem entry_valid (n d i : ℕ) : (entry n d i).card ≤ d := by
  rw [entry]
  split
  next h => exact (in_terms _).mp h.choose_spec.1
  next => simp

theorem entry_rank (hi : i < (terms n d).card) :
    place d (entry n d i) = i := by
  have ex : i ∈ (terms n d).image (place d) := by
    rw [positions]
    exact mem_range.mpr hi
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ex
  rw [entry_at ((in_terms _).mp hs)]

theorem exists_first (d : ℕ) (x : Point n) : ∃ a, entry n d a ⊆ x :=
  ⟨place d (∅ : Point n),by rw [entry_at (by simp)]; simp⟩

/-- The direction of the scan is from high to low indices. -/
def list (n d : ℕ) : Order (id : Point n → Point n) d where
  pos := entry n d
  neg := fun _ => ∅
  rule x := Nat.find (exists_first d x)
  width i := by simpa using entry_valid n d i
  success x := ⟨Nat.find_spec (exists_first d x),disjoint_empty_left _⟩
  first x i passes := Nat.find_min' (exists_first d x) passes.1

theorem wins {S A : Point n} (width : S.card ≤ d)
    (high : S ⊆ tailBits n b) (low : ∀ i ∈ A, i.val < b)
    (full : S.card = d ∨ A = ∅) :
    (list n d).rule (S ∪ A) = place d S := by
  have best : (list n d).rule (S ∪ A) ≤ place d S := by
    refine (list n d).first _ _ ?_
    change test (entry n d _) ∅ (S ∪ A)
    rw [entry_at width]
    exact ⟨subset_union_left,disjoint_empty_left _⟩
  let j := (list n d).rule (S ∪ A)
  have atj := entry_rank (lt_of_le_of_lt best (place_bound width))
  change place d (entry n d j) = j at atj
  have sub : entry n d j ⊆ S ∪ A := ((list n d).success _).1
  by_cases same : entry n d j = S
  · rw [same] at atj
    exact atj.symm
  have cost : (entry n d j).card ≤ S.card ∨ A = ∅ := by
    rcases full with q|q
    · exact Or.inl ((entry_valid n d j).trans_eq q.symm)
    · exact Or.inr q
  have lt := place_lt width (key_lt (strict high low cost sub same))
  rw [atj] at lt
  exact False.elim ((not_lt_of_ge best) lt)

def lowerBits (n b : ℕ) : Point n := univ.filter (fun i => i.val < b)

theorem lower_card (le : b ≤ n) : (lowerBits n b).card = b := by
  have z : lowerBits n b = univ \ tailBits n b := by
    ext i
    simp [lowerBits,tailBits]
  have k := card_sdiff_add_card_inter (univ : Point n) (tailBits n b)
  rw [univ_inter,tail_card,card_univ,Fintype.card_fin,←z] at k
  omega

theorem full_size {S : Point n} (le : b ≤ n)
    (width : S.card = d) (hi : S ⊆ tailBits n b) :
    2^b ≤ (region (list n d) (place d S)).card := by
  have size : (lowerBits n b).powerset.card = 2^b := by rw [card_powerset, lower_card le]
  rw [← size]
  apply card_le_card_of_injOn (fun A => S ∪ A)
  · intro A ha
    apply mem_region.mpr
    exact wins width.le hi (fun i h => (mem_filter.mp (mem_powerset.mp ha h)).2)
      (Or.inl width)
  · have diff : ∀ A ∈ (lowerBits n b).powerset, (S ∪ A) \ S = A := by
      intro A ha
      have sep : Disjoint A S := by
        apply disjoint_left.mpr
        intro i a s
        exact (not_lt_of_ge (mem_filter.mp (hi s)).2) (mem_filter.mp (mem_powerset.mp ha a)).2
      ext i
      simp only [mem_sdiff,mem_union]
      constructor
      · intro he; exact he.1.resolve_left he.2
      · intro he; exact ⟨Or.inr he, disjoint_left.mp sep he⟩
    intro A ha B hb eq
    exact (diff A ha).symm.trans ((congrArg (fun T => T \ S) eq).trans (diff B hb))

theorem realized (lt : h < 2^n) {S : Point n} (hs : S ∈ slots n d h) :
    S.card ≤ d ∧ h < (region (list n d) (place d S)).card := by
  by_cases base : h = 0
  · subst h
    have width : S.card ≤ d := by simpa [slots] using hs
    refine ⟨width,card_pos.mpr ⟨S,mem_region.mpr ?_⟩⟩
    simpa using wins (A := ∅) width (b := 0) (by simp [tailBits])
      (by simp) (Or.inr rfl)
  · rw [slots, if_neg base] at hs
    obtain ⟨high,width⟩ := mem_powersetCard.mp hs
    have pos := Nat.pos_of_ne_zero base
    exact ⟨width.le,lt_of_lt_of_le (bits_bounds pos).2 (full_size (fits pos lt) width high)⟩

end Scan

end Direct.First
