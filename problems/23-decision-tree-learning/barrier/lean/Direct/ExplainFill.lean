import Direct.ExplainTop

/-! Two counting inequalities on the Boolean cube. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

variable {I : Type} [DecidableEq I]

/-- Replacing bits on S while carrying the original bits on S along
is injective, even when the replacements depend on the input. -/
theorem refill (C E : Finset (Finset I)) (S : Finset I)
    (h : ∀ X ∈ C, ∃ Y ∈ E, ∀ i ∉ S, (i ∈ X ↔ i ∈ Y)) :
    C.card ≤ E.card * 2 ^ S.card := by
  have hh : ∀ X : C, ∃ Y : E, ∀ i ∉ S, (i ∈ X.val ↔ i ∈ Y.val) := by
    intro X
    obtain ⟨Y,hy,e⟩ := h _ X.property
    exact ⟨⟨Y,hy⟩,e⟩
  let g : C → E := fun X => Classical.choose (hh X)
  let u : C → E × ↥S.powerset := fun X =>
    (g X,⟨X.val ∩ S,mem_powerset.mpr inter_subset_right⟩)
  suffices Function.Injective u by
    simpa [card_powerset] using Fintype.card_le_of_injective u this
  intro X Y he
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ S
  · have eq : X.val ∩ S = Y.val ∩ S := congrArg (fun z => z.2.val) he
    simpa [hi] using (show i ∈ X.val ∩ S ↔ i ∈ Y.val ∩ S by rw [eq])
  have eq : (g X).val = (g Y).val := congrArg (fun z => z.1.val) he
  have spec : ∀ A : C, i ∈ A.val ↔ i ∈ (g A).val :=
    fun A => Classical.choose_spec (hh A) _ hi
  exact (spec X).trans (by rw [eq]; exact (spec Y).symm)

def patch (B X A : Finset I) := (X \ B) ∪ (A ∩ B)

theorem patch_here {B X A : Finset I} {i} (hi : i ∈ B) :
    i ∈ patch B X A ↔ i ∈ A := by simp [patch,hi]

theorem patch_away {B X A : Finset I} {i} (hi : i ∉ B) :
    i ∈ patch B X A ↔ i ∈ X := by simp [patch,hi]

variable [Fintype I]

abbrev size (I : Type) [Fintype I] := Fintype.card (Finset I)

theorem pinned (C : Finset (Finset I)) (B tag : Finset I)
    (h : ∀ X ∈ C, matchOn B X tag) : C.card * 2 ^ B.card ≤ size I := by
  let g : C × ↥B.powerset → Finset I := fun z => patch B z.1.val z.2.val
  suffices Function.Injective g by
    simpa only [size,Fintype.card_prod,Fintype.card_coe,card_powerset] using Fintype.card_le_of_injective g this
  rintro ⟨⟨X,hX⟩,⟨A,hA⟩⟩ ⟨⟨Y,hY⟩,⟨D,hD⟩⟩ eq
  have e (i : I) : i ∈ patch B X A ↔ i ∈ patch B Y D := by
    change patch B X A = patch B Y D at eq
    rw [eq]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change X = Y
    ext i
    by_cases hi : i ∈ B
    · exact (h X hX i hi).trans (h Y hY i hi).symm
    simpa only [patch_away hi] using e i
  change A = D
  ext i
  by_cases hi : i ∈ B
  · simpa only [patch_here hi] using e i
  exact iff_of_false (fun k => hi (mem_powerset.mp hA k))
    (fun k => hi (mem_powerset.mp hD k))

variable {K : Type} [Field K]

theorem plentiful {S : Finset I} {f : Map I K} (ok : maximal f S) :
    size I ≤ (univ.filter (fun A => f A ≠ 0)).card * 2^S.card := by
  rw [size, ← card_univ]
  apply refill
  intro X _
  obtain ⟨Y,e,hy⟩ := free_of_maximal ok X
  exact ⟨Y,mem_filter.mpr ⟨mem_univ _,hy⟩,e⟩

end Direct.Explain
