import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# A bound on total support up to a rank cutoff

This part counts on one finite list of distinct partners, ordered by first
meeting time. A first meeting has rank zero. The threshold h includes
ranks 0 through h-1. The application to both lists of an arbitrary sequence
of matchings is in PrefixReach.
-/

namespace IrvingLeather.Prefix
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000
variable {n : ℕ}
abbrev Label (n : ℕ) := Fin n

def rank (t : Label n → ℕ) (y : Label n) : ℕ :=
  #{z | t z < t y}

def met (t : Label n → ℕ) (T : ℕ) : Finset (Label n) :=
  univ.filter fun y => t y ≤ T

def early (t : Label n → ℕ) (T h : ℕ) : Finset (Label n) :=
  (met t T).filter fun y => rank t y < h

def deposit (t : Label n → ℕ) (s : Label n → Finset (Label n))
    (T h : ℕ) (y : Label n) : ℕ :=
  if t y ≤ T then #{z ∈ early t T h | t z < t y ∧ y ∈ s z} else 0

def weight (z : Finset (Label n)) (v : Label n → ℕ) (y : Label n) : ℕ :=
  if y ∈ z then v y else 0

variable (t : Label n → ℕ) (s : Label n → Finset (Label n)) (T h : ℕ)

lemma rank_lt {x y : Label n} (e : t x < t y) : rank t x < rank t y := by
  refine card_lt_card ⟨fun i hi => ?_,fun hb => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hi).2 e⟩
  · have hh := hb (show x ∈ univ.filter (fun i => t i < t y) from
        mem_filter.mpr ⟨mem_univ _,e⟩)
    exact (Nat.lt_irrefl _) (mem_filter.mp hh).2

lemma earlier_set {y : Label n} (hy : y ∈ early t T h) :
    ((early t T h).filter fun i => t i < t y) = univ.filter fun i => t i < t y := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hy
  ext i
  simp only [early,mem_filter,mem_univ,true_and]
  exact ⟨fun u => u.2, fun u => ⟨⟨mem_filter.mpr ⟨mem_univ _,
    le_trans (Nat.le_of_lt u) (mem_filter.mp hm).2⟩,lt_trans (rank_lt t u) hr⟩,u⟩⟩

lemma early_card (inj : Set.InjOn t (met t T : Set (Label n))) :
    #(early t T h) = min h #(met t T) := by
  let E := early t T h
  have sub : E ⊆ met t T := filter_subset _ _
  have le : #E ≤ h := by
    by_cases hem : E.Nonempty
    · obtain ⟨y,hy,hm⟩ := E.exists_max_image t hem
      have hsub : E ⊆ insert y (univ.filter fun i => t i < t y) := by
        intro i hi
        obtain eq|lt := (hm i hi).eq_or_lt
        · exact mem_insert.mpr (.inl (inj (sub hi) (sub hy) eq))
        · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,lt⟩))
      have h1 := card_le_card hsub
      rw [card_insert_of_not_mem (by simp)] at h1
      have h2 : rank t y < h := (mem_filter.mp hy).2
      exact h1.trans (show rank t y + 1 ≤ h from h2)
    · simp [not_nonempty_iff_eq_empty.mp hem]
  by_cases eq : E = met t T
  · show #E = _
    rw [eq] at le ⊢
    exact (min_eq_right le).symm
  have ne : (met t T \ E).Nonempty :=
    sdiff_nonempty.mpr (fun he => eq (Subset.antisymm sub he))
  obtain ⟨y,hy,hm⟩ := exists_min_image _ t ne
  obtain ⟨hy',out⟩ := mem_sdiff.mp hy
  have ry : h ≤ rank t y :=
    Nat.le_of_not_lt fun hr => out (mem_filter.mpr ⟨hy',hr⟩)
  have hsub : (univ.filter fun i => t i < t y) ⊆ E := by
    intro i hi
    have e := (mem_filter.mp hi).2
    apply Classical.byContradiction
    intro hno
    have hi' : i ∈ met t T := mem_filter.mpr
      ⟨mem_univ _,le_trans (Nat.le_of_lt e) (mem_filter.mp hy').2⟩
    exact (Nat.not_le_of_lt e) (hm i (mem_sdiff.mpr ⟨hi',hno⟩))
  have lower := ry.trans (card_le_card hsub)
  exact le_antisymm (le_min le (card_le_card sub)) ((min_le_left _ _).trans lower)

lemma prior_card (inj : Set.InjOn t (met t T : Set (Label n)))
    {y : Label n} (hy : t y ≤ T) :
    #{i ∈ early t T h | t i < t y} = min (rank t y) h := by
  by_cases e : rank t y < h
  · rw [earlier_set t T h (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,e⟩),
      min_eq_left e.le]
    rfl
  have sub : (univ.filter fun i => t i < t y) ⊆ met t T :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,
      le_trans (Nat.le_of_lt (mem_filter.mp hi).2) hy⟩
  have lt (i : Label n) (hi : i ∈ early t T h) : t i < t y := by
    have h1 : rank t i < h := (mem_filter.mp hi).2
    by_contra! hn
    have h2 : rank t y ≤ rank t i := by
      apply card_le_card
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 hn⟩
    exact e (lt_of_le_of_lt h2 h1)
  rw [filter_true_of_mem lt,early_card t T h inj,
      min_eq_left ((le_of_not_gt e).trans (card_le_card sub)),min_eq_right (le_of_not_gt e)]

lemma rank_sum (inj : Set.InjOn t (met t T : Set (Label n))) :
    2 * (∑ y ∈ early t T h, rank t y) + #(early t T h) =
    #(early t T h) * #(early t T h) := by
  let E := early t T h
  let f (y i : Label n) := if t i < t y then 1 else 0
  have count (y : Label n) (hy : y ∈ E) : (∑ i ∈ E, f y i) = rank t y := by
    simp only [f,E,sum_boole, Nat.cast_id,earlier_set t T h hy,rank]
  have h1 : (∑ y ∈ E, ∑ i ∈ E, f y i) = ∑ y ∈ E, rank t y := sum_congr rfl count
  have h2 : (∑ y ∈ E, ∑ i ∈ E, f i y) = ∑ y ∈ E, rank t y := by
    rw [sum_comm,h1]
  have h3 (y : Label n) (hy : y ∈ E) :
      (∑ i ∈ E, (f y i + f i y)) + 1 = #E := by
    calc
      _ = ∑ i ∈ E, (f y i + f i y + (if i = y then 1 else 0)) := by
        simp [sum_add_distrib,hy]
      _ = ∑ _i ∈ E, (1 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        by_cases e : i = y
        · simp [e,f]
        have ne : t i ≠ t y := fun hh =>
          e (inj (mem_filter.mp hi).1 (mem_filter.mp hy).1 hh)
        rcases lt_or_gt_of_ne ne with hl|hl
        · simp [f,e,hl,not_lt.mpr hl.le]
        · simp [f,e,hl,not_lt.mpr hl.le]
      _ = _ := by simp
  have p := sum_congr (s₁ := E) rfl h3
  simp only [sum_add_distrib,h1,h2] at p
  simp at p
  rw [two_mul]
  exact p

lemma coverage
    (reach : ∀ y, t y ≤ T → ∀ z, t z ≤ t y → z ∈ s y) :
    (∑ i ∈ early t T h, rank t i) + #(early t T h) +
    (∑ y, deposit t s T h y) ≤ ∑ i ∈ early t T h, #(s i) := by
  let E := early t T h
  let M := met t T
  let D (i : Label n) := M.filter (fun y => t i < t y ∧ y ∈ s i)
  have double : (∑ y, deposit t s T h y) = ∑ i ∈ E, #(D i) := by
    calc
      _ = ∑ y ∈ M, ∑ i ∈ E, (if t i < t y ∧ y ∈ s i then 1 else 0 : ℕ) := by
        simp only [M,met,sum_filter,deposit,E,sum_boole,Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        simp [D]
  have single (i : Label n) (hi : i ∈ E) : rank t i + 1 + #(D i) ≤ #(s i) := by
    have h := (mem_filter.mp hi).1
    have ti := (mem_filter.mp h).2
    let A := insert i (univ.filter fun y => t y < t i)
    have dis : Disjoint A (D i) := by
      apply disjoint_left.mpr
      intro z hz ha
      have e := (mem_filter.mp ha).2.1
      rcases mem_insert.mp hz with rfl|hh
      · exact lt_irrefl _ e
      · exact (not_lt.mpr e.le) (mem_filter.mp hh).2
    have sub : A ∪ D i ⊆ s i := by
      intro y hy
      rcases mem_union.mp hy with a|b
      · apply reach i ti
        rcases mem_insert.mp a with rfl|hm
        · exact le_rfl
        · exact (mem_filter.mp hm).2.le
      · exact (mem_filter.mp b).2.2
    have hs := card_le_card sub
    rw [card_union_of_disjoint dis] at hs
    unfold A at hs
    rw [card_insert_of_not_mem (by simp)] at hs
    exact hs
  have b := sum_le_sum single
  simp only [sum_add_distrib] at b
  simp at b
  rw [double]
  exact b

lemma weight_sum (v : Label n → ℕ) :
    (∑ i, weight (early t T h) v i) = ∑ i ∈ early t T h, v i := by
  unfold weight
  rw [← sum_filter (p := fun i => i ∈ early t T h)]
  simp

end
end IrvingLeather.Prefix
