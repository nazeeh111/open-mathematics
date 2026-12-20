import Direct.BandPolynomial
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Selecting a maximal raw coefficient over any field, with a separate mask. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

variable {I J K : Type} [Field K]

/-- Agreement on the displayed coordinates. Boolean vectors are sets
of their one positions. -/
def matchOn (S X Y : Finset I) := ∀ i ∈ S, (i ∈ X ↔ i ∈ Y)

/-- A set of coordinates that are free to vary to make f nonzero.
Here and below the coefficient functions use all the mask variables. -/
def extendsOn (S : Finset I) (f : Map I K) :=
  ∀ X : Finset I, ∃ Y : Finset I, (∀ i ∉ S, (i ∈ X ↔ i ∈ Y)) ∧ f Y ≠ 0

def maximal (f : Map I K) (S : Finset I) :=
  cf f S ≠ 0 ∧ ∀ T, S ⊂ T → cf f T = 0

variable [DecidableEq I]

/-- Translate only bits outside S. As long as all proper supersets
have zero coefficient, the S-coefficient is unchanged. -/
theorem shift (f : Map I K) {S : Finset I} (X : Finset I) (dis : Disjoint S X)
    (ann : ∀ T, S ⊂ T → cf f T = 0) :
    cf (fun A => f (X ∪ A)) S = cf f S := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i X hi ih =>
    have miss : i ∉ S := fun h => disjoint_left.mp dis h (mem_insert_self _ _)
    have dx : Disjoint S X := disjoint_left.mpr fun _ a b =>
      disjoint_left.mp dis a (mem_insert_of_mem b)
    have h : ∀ T, S ⊆ T → cf (pin f i true) T = cf f T := by
      intro T sub
      by_cases here : i ∈ T
      · rw [pin_in true here,ann T ⟨sub,fun e => miss (e here)⟩]
      have lt : S ⊂ insert i T :=
        ⟨sub.trans (subset_insert _ _),fun e => miss (e (mem_insert_self _ _))⟩
      exact sub_eq_zero.mp ((link f here).symm.trans (ann _ lt))
    have key := ih (pin f i true) dx (fun T ht => (h _ ht.1).trans (ann _ ht))
    rw [h _ Subset.rfl] at key
    simpa only [pin,setBit,if_true,insert_union] using key

theorem free_of_maximal {f : Map I K} {S : Finset I} (ok : maximal f S) :
    extendsOn S f := by
  intro X
  let Y := X \ S
  have e := shift f Y (show Disjoint S Y from
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h) ok.2
  have ex : ∃ A ∈ S.powerset, f (Y ∪ A) ≠ 0 := by
    by_contra! h
    apply ok.1
    rw [←e]
    exact sum_eq_zero fun A ha => by simp only [h A ha,mul_zero]
  obtain ⟨A,ha,live⟩ := ex
  refine ⟨Y ∪ A,?_,live⟩
  intro i hi
  have no : i ∉ A := fun h => hi (mem_powerset.mp ha h)
  simp [Y,hi,no]

variable [Fintype I]

theorem choose_monomial (f : Map I K) (live : ∃ X, f X ≠ 0) : ∃ S, maximal f S := by
  obtain ⟨X,hX⟩ := live
  let U := univ.filter (fun S => cf f S ≠ 0)
  have has : U.Nonempty := by
    by_contra h
    apply hX
    rw [← inversion f X]
    apply sum_eq_zero
    intro S _
    exact Classical.byContradiction (fun ne => h ⟨S,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
  obtain ⟨S,hs,best⟩ := exists_max_image U card has
  exact ⟨S,(mem_filter.mp hs).2,fun T strict => Classical.byContradiction fun ne =>
    (not_le_of_gt (card_lt_card strict)) (best T (mem_filter.mpr ⟨mem_univ _,ne⟩))⟩

/-- The raw coefficient, regarded as a function of the mask. -/
def raw (p : Finset I → Finset J → K) (S : Finset I) : Map J K :=
  fun Z => cf (fun X => p X Z) S

def totalBelow (t : ℕ) (p : Finset I → Finset J → K) :=
  ∀ (S : Finset I) (T : Finset J), t ≤ S.card + T.card → cf (raw p S) T = 0

structure Top (p : Finset I → Finset J → K) (S : Finset I) (T : Finset J) : Prop where
  nonzero : maximal (raw p S) T
  higher : ∀ U, S ⊂ U → ∀ Z, raw p U Z = 0

omit [DecidableEq I] [Fintype I] in
theorem Top.at_mask {p : Finset I → Finset J → K} {S T} (top : Top p S T)
    {Z} (here : raw p S Z ≠ 0) : maximal (fun X => p X Z) S :=
  ⟨here,fun U h => top.higher U h Z⟩

variable [Fintype J] [DecidableEq J]

theorem pick_top {t : ℕ} {p : Finset I → Finset J → K}
    (low : totalBelow t p) (ne : ∃ X Z, p X Z ≠ 0) :
    ∃ S T, Top p S T ∧ S.card + T.card < t := by
  obtain ⟨X,Z,e⟩ := ne
  let U := univ.filter (fun S => ∃ z, raw p S z ≠ 0)
  obtain ⟨B,b⟩ := choose_monomial (fun x => p x Z) ⟨X,e⟩
  have live : U.Nonempty := ⟨B,mem_filter.mpr ⟨mem_univ _,Z,b.1⟩⟩
  obtain ⟨S,hS,largest⟩ := exists_max_image U card live
  obtain ⟨T,ht⟩ := choose_monomial (raw p S) (mem_filter.mp hS).2
  refine ⟨S,T,⟨ht,?_⟩,lt_of_not_ge (fun h => ht.1 (low S T h))⟩
  intro A strict z
  by_contra notZero
  exact (not_le_of_gt (card_lt_card strict))
    (largest A (mem_filter.mpr ⟨mem_univ _,z,notZero⟩))

end Direct.Explain
