import Direct.SectionSpliceSample
import Direct.SectionSpliceTable
import Direct.SectionPriceScan
import Direct.SectionPriceSplice

/-!
# A switch list from one anchor and a universal sample

The implementation learns the partition, tests for full factors, and
extends only subfamilies of total width at most the switch width minus
one. A single positive edge in the sample supplies a reference word for
every trial. The support, active set and product structure are all hidden.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I J : Type} [Fintype J] {W : J → Input (I ⊕ I)} {d : ℕ}
    {f E : Event I} {B : Finset I} {order : List I} {i : I} {p q b : ℕ}

section Witness

variable [LinearOrder J]

def positive (W : J → Input (I ⊕ I)) (E : Event I) : Option (Input I) :=
  let rows := univ.filter fun j => E (first (W j)) = true
  if h : rows.Nonempty then some (first (W (rows.min' h))) else none

theorem positive_sound {w : Input I} (hw : positive W E = some w) : E w = true := by
  unfold positive at hw
  dsimp only at hw
  split at hw
  · next h =>
      rw [← Option.some.inj hw]
      exact (mem_filter.mp (min'_mem _ h)).2
  · contradiction

theorem positive_complete [DecidableEq I] (h : Universal W (6*d)) (c : Certified E (d+d))
    (yes : ∃ x, E x = true) : ∃ w, positive W E = some w ∧ E w = true := by
  obtain ⟨j, hj⟩ := (h.first.hit (c.weaken (by omega))).mpr yes
  have pos : (univ.filter fun k => E (first (W k)) = true).Nonempty :=
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  refine ⟨first (W (min' _ pos)), ?_, (mem_filter.mp (min'_mem _ pos)).2⟩
  simp only [positive, dif_pos pos]

end Witness

variable [DecidableEq I] [Fintype I]

/-- Enumerate each proper factor once, in the order of the surviving
representatives. -/
def proper (W : J → Input (I ⊕ I)) (order : List I) (E : Event I) : List (Finset I) :=
  let T := table (sampled W E) order
  ((order.filter (visible W E)).map (lookup T)).dedup

theorem proper_eq (h : Universal W (6*d)) (c : Certified E (d+d))
    (all : order.toFinset = univ) (yes : ∃ x, E x = true) :
    (proper W order E).toFinset = retained E (lookup (table (sampled W E) order)) := by
  have fac := table_factors (h.exact c) all
  rw [← fac.retained_eq yes (h.visible c)]
  have mem (j : I) : j ∈ order := List.mem_toFinset.mp (all.symm ▸ mem_univ j)
  ext C
  simp only [proper, List.mem_toFinset, List.mem_dedup, List.mem_map, List.mem_filter,
    mem_image, mem_filter, mem_univ, mem]

/-- Build supports by successively extending affordable subfamilies. -/
def supports (W : J → Input (I ⊕ I)) (order : List I) (E : Event I) (k : ℕ) :=
  (Price.scan card k (proper W order E)).1.image fun S => S.biUnion id

theorem supports_eq (h : Universal W (6*d)) (c : Certified E (d+d))
    (all : order.toFinset = univ) (yes : ∃ x, E x = true) (k : ℕ) :
    supports W order E k =
      Price.unions (retained E (lookup (table (sampled W E) order))) k := by
  have fresh : (proper W order E).Nodup := List.nodup_dedup _
  rw [supports, (Price.scan_spec card k fresh).1, proper_eq h c all yes, Price.unions]

variable [LinearOrder J]

def candidates (W : J → Input (I ⊕ I)) (order : List I) (f : Event I) (i : I) (b : ℕ) :
    Finset (Finset I) :=
  let E := edge f i
  match positive W E with
  | none => ∅
  | some w =>
    ((supports W order E (b-1)).image (names W f i w)).filter fun B =>
      B.Nonempty ∧ B.card ≤ b

theorem candidates_size (mem : B ∈ candidates W order f i b) : B.Nonempty ∧ B.card ≤ b := by
  unfold candidates at mem
  dsimp only at mem
  split at mem
  · simp at mem
  · exact (mem_filter.mp mem).2

/-- The learner does not receive the switch or its activity witness. -/
theorem mem_candidates (h : Universal W (6*d)) (c : Certified f d)
    (all : order.toFinset = univ) (sw : Switch f B) (hi : i ∈ B)
    (used : ∀ j ∈ B, Essential f j) (size : B.card ≤ b) :
    B ∈ candidates W order f i b := by
  obtain ⟨w, found, hw⟩ := positive_complete h (c.edge i) (used i hi)
  have fac := table_factors (h.exact (c.edge i)) all
  have bound : (B.erase i).card ≤ b - 1 := by
    rw [card_erase_of_mem hi]
    exact Nat.sub_le_sub_right size _
  obtain ⟨U, hu, _, recover⟩ := Price.unions_recover fac (sw.split hi hw) bound
  simp only [candidates, found]
  refine mem_filter.mpr ⟨mem_image.mpr ⟨U, ?_, h.names c sw used (recover w hw)⟩,
    ⟨i, hi⟩, size⟩
  rwa [supports_eq h (c.edge i) all ⟨w, hw⟩]

theorem candidates_bound (h : Universal W (6*d)) (c : Certified f d)
    (all : order.toFinset = univ)
    (dense : p * 2 ^ Fintype.card I ≤ q * (Price.solutions (edge f i)).card) (b : ℕ) :
    (candidates W order f i b).card * p ≤ 2 ^ (b-1) * q := by
  cases found : positive W (edge f i) with
  | none => simp [candidates, found]
  | some w =>
    have fac := table_factors (h.exact (c.edge i)) all
    simp only [candidates, found]
    apply (Nat.mul_le_mul_right p ((card_filter_le _ _).trans card_image_le)).trans
    rw [supports_eq h (c.edge i) all ⟨w, positive_sound found⟩]
    exact Price.unions_bound fac dense (b-1)

end Direct.Section.Splice
