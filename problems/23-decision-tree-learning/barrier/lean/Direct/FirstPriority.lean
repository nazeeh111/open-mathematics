import Direct.FirstSamples

/-! Order the positive terms by the sum of their one-based indices. On inputs with many ones, the first matching term uses the d largest positions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {n b d : ℕ}

namespace Scan

def score (S : Point n) : ℕ := ∑ i ∈ S, (i.val+1)

theorem part (S T : Point n) : score (S \ T) + score (S ∩ T) = score S := by
  have sep : Disjoint (S \ T) (S ∩ T) := by
    exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
  have both : (S \ T) ∪ (S ∩ T) = S := by
    ext i
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  rw [score,score,←sum_union sep,both,score]

/-- Replacing a nonempty set of entries at least b by at most as many
entries below b strictly lowers the score. -/
theorem priority {S T : Point n} (miss : ¬ S ⊆ T)
    (few : (T \ S).card ≤ (S \ T).card)
    (big : ∀ i ∈ S \ T, b ≤ i.val) (small : ∀ i ∈ T \ S, i.val < b) :
    score T < score S := by
  have lo : (S \ T).card * (b+1) ≤ score (S \ T) := by
    rw [score, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => Nat.succ_le_succ (big i hi))
  have hi : score (T \ S) ≤ (T \ S).card * b := by
    rw [score, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum small
  obtain ⟨i,hiS,hnT⟩ := not_subset.mp miss
  have nz := card_pos.mpr (show (S \ T).Nonempty from ⟨i,mem_sdiff.mpr ⟨hiS,hnT⟩⟩)
  have a : score (S \ T) + score (S ∩ T) = score S := by
    exact part S T
  have c : score (T \ S) + score (S ∩ T) = score T := by
    rw [inter_comm]
    exact part T S
  have z := Nat.mul_le_mul_right b few
  rw [Nat.mul_succ] at lo
  omega

theorem strict {S T A : Point n} (dis : S ⊆ tailBits n b)
    (low : ∀ i ∈ A, i.val < b) (budget : T.card ≤ S.card ∨ A = ∅)
    (sub : T ⊆ S ∪ A) (ne : T ≠ S) : score T < score S := by
  have miss : ¬ S ⊆ T := by
    intro s
    rcases budget with card|nul
    · exact ne (eq_of_subset_of_card_le s card).symm
    · subst A
      rw [union_empty] at sub
      exact ne (Subset.antisymm sub s)
  apply priority (b := b) miss
  · rcases budget with card|nul
    · have a := card_sdiff_add_card_inter T S
      have c := card_sdiff_add_card_inter S T
      rw [inter_comm] at a
      omega
    · subst A
      rw [union_empty] at sub
      simp [sdiff_eq_empty_iff_subset.mpr sub]
  · exact fun i hi => (mem_filter.mp (dis (mem_sdiff.mp hi).1)).2
  · intro i hi
    obtain ⟨it,ns⟩ := mem_sdiff.mp hi
    exact low i ((mem_union.mp (sub it)).resolve_left ns)

/-- A finite tie breaker used only between different terms with the
same score. -/
def tie (S : Point n) := Fintype.equivFin (Point n) S
def key (S : Point n) := score S * Fintype.card (Point n) + (tie S).val

theorem key_lt {S T : Point n} (lt : score S < score T) : key S < key T := by
  have h := Nat.mul_le_mul_right (Fintype.card (Point n))
    (show score S + 1 ≤ score T from lt)
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left (tie S).isLt _).trans_le (h.trans (Nat.le_add_right _ _))

theorem key_inj : Function.Injective (key (n := n)) := by
  intro S T eq
  rcases lt_trichotomy (score S) (score T) with lt|e|gt
  · exact False.elim ((key_lt lt).ne eq)
  · rw [key,key,e] at eq
    exact (Fintype.equivFin (Point n)).injective (Fin.ext (Nat.add_left_cancel eq))
  · exact False.elim ((key_lt gt).ne eq.symm)

def terms (n d : ℕ) : Finset (Point n) := univ.filter (fun S => S.card ≤ d)

@[simp] theorem in_terms (S : Point n) : S ∈ terms n d ↔ S.card ≤ d := by
  simp [terms]

def place (d : ℕ) (S : Point n) := ((terms n d).filter (fun T => key S < key T)).card

theorem place_lt {S T : Point n} (valid : S.card ≤ d) (lt : key T < key S) :
    place d S < place d T := by
  unfold place
  apply card_lt_card
  constructor
  · intro A ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,lt.trans (mem_filter.mp ha).2⟩
  · intro sub
    have r := sub (mem_filter.mpr ⟨(in_terms _).mpr valid,lt⟩)
    exact (lt_irrefl _) (mem_filter.mp r).2

theorem place_inj : Set.InjOn (place d) (terms n d : Set (Point n)) := by
  intro S hs T ht eq
  rcases lt_trichotomy (key S) (key T) with lt|e|gt
  · exact False.elim ((place_lt ((in_terms T).mp ht) lt).ne eq.symm)
  · exact key_inj e
  · exact False.elim ((place_lt ((in_terms S).mp hs) gt).ne eq)

theorem place_bound {S : Point n} (valid : S.card ≤ d) :
    place d S < (terms n d).card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun sub => ?_⟩
  exact (lt_irrefl _) (mem_filter.mp (sub ((in_terms S).mpr valid))).2

theorem positions (n d : ℕ) : (terms n d).image (place d) = range (terms n d).card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (place_bound ((in_terms S).mp hs))
  · rw [card_range, card_image_of_injOn place_inj]
end Scan

end Direct.First
