import Monotone.Rank
import Mathlib.Data.Finset.Card

/-! What survives after the two simulated paths. The low variables
are Boolean. The functions of these variables can be nonmonotone. -/
namespace CubeTree.Hits

open Finset
variable {I C : Type} [DecidableEq I]

def Determines (S : Finset I) (f : (I → Bool) → Bool) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def patch (S : Finset I) (a x : I → Bool) (i : I) : Bool :=
  if i ∈ S then a i else x i

def Covers (U : Finset I) (E : C → Finset I) : Prop :=
  ∀ c, (E c).Nonempty → ∃ i ∈ E c, i ∈ U

/-- Discarding a simulated assignment does not discard its hitting property. -/
theorem simulation (F : C → (I → Bool) → Bool) (E : C → Finset I)
    (D : Finset I) (p : I → Bool) (b : Bool)
    (forced : ∀ c x, (∀ i ∈ D, x i = p i) → F c x = b)
    (suff : ∀ c, Determines (E c) (F c))
    (live : ∀ c, (E c).Nonempty → ∃ x y, F c x ≠ F c y) :
    Covers D E := by
  intro c h
  by_contra miss
  have same (x : I → Bool) : F c x = b := by
    apply Eq.trans _ (forced c (patch D p x) (by intro i hi; simp [patch,hi]))
    apply suff c
    intro i hi
    have no : i ∉ D := fun e => miss ⟨i,hi,e⟩
    simp [patch,no]
  obtain ⟨x,y,hxy⟩ := live c h
  exact hxy ((same x).trans (same y).symm)

/-- Arbitrary actual replies work, even when they contradict the simulation. -/
theorem shrink {F : (I → Bool) → Bool} {E : Finset I}
    (det : Determines E F) (U : Finset I) (a : I → Bool) :
    Determines (E \ U) (fun x => F (patch U a x)) := by
  intro x y h
  apply det
  intro i hi
  by_cases hu : i ∈ U
  · simp [patch,hu]
  · simpa [patch,hu] using h i (mem_sdiff.mpr ⟨hi,hu⟩)

theorem reduce {U : Finset I} {E : C → Finset I} {r : ℕ}
    (bounded : ∀ c, (E c).card ≤ r+1) (hit : Covers U E) (c : C) :
    (E c \ U).card ≤ r := by
  by_cases h : (E c).Nonempty
  · obtain ⟨i,hi,hu⟩ := hit c h
    have strict : E c \ U ⊂ E c :=
      ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub hi)).2 hu⟩
    exact Nat.le_of_lt_succ ((card_lt_card strict).trans_le (bounded c))
  · simp [not_nonempty_iff_eq_empty.mp h]

omit [DecidableEq I] in
theorem done (F : C → (I → Bool) → Bool) (D : Finset I) (p : I → Bool)
    (b : Bool) (forced : ∀ c x, (∀ i ∈ D, x i = p i) → F c x = b)
    (empty : ∀ c, Determines ∅ (F c)) (c : C) (x : I → Bool) : F c x = b :=
  (empty c x p (by simp)).trans (forced c p (by simp))

/-- Two extremal runs decide the targeted-projection predicate.
The predicate can be one even when a member outside Y is present
as a formal slot. -/
theorem target (G : (I → Bool) → Bool)
    (Y : Finset I)
    (shape : (∃ b, ∀ y, G y = b) ∨ ∃ i, ∀ y, G y = y i) :
    (G (fun i => decide (i ∈ Y)) ≠ G (fun _ => false)) ↔
      ∃ i ∈ Y, ∀ y, G y = y i := by
  constructor
  · intro diff
    rcases shape with ⟨b,h⟩|⟨i,h⟩
    · exact (diff ((h _).trans (h _).symm)).elim
    · rw [h,h] at diff
      exact ⟨i,by simpa using diff,h⟩
  · rintro ⟨i,hi,h⟩
    rw [h,h]
    simp [hi]

/-- Once the predicate is true on a real cylinder, a least point
and monotonicity pin down a single request on the cylinder. -/
theorem one_request (G : C → (I → Bool) → Bool) (lo : C)
    (Y : Finset I) (ordered : ∀ c y, G lo y = true → G c y = true)
    (active : ∀ c, ∃ i ∈ Y, ∀ y, G c y = y i) :
    ∃ i ∈ Y, ∀ c y, G c y = y i := by
  obtain ⟨i,hi,h⟩ := active lo
  refine ⟨i,hi,?_⟩
  intro c y
  obtain ⟨j,_,other⟩ := active c
  let test := fun u => decide (u = i)
  have eq := ordered c test (by rw [h]; simp [test])
  rw [other] at eq
  have ji : j = i := by simpa [test] using eq
  rw [other,ji]

end CubeTree.Hits
