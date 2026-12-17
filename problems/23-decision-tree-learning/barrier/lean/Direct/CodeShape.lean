import Direct.RankCompress
import Direct.Repair

/-!
Shape of the code needed for the parity construction. A word belongs
to the image if it is consistent with an image word on each small
subset separately. The code itself is built below from the tensor grid.
-/

open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {m N l : ℕ}

def Reads (E : Hom m N) (l : ℕ) (Z : Finset (Fin N)) (v : Word m → Bit) :=
  ∃ R : Finset (Fin N), R.card ≤ l ∧ (∀ i ∈ R, i ∉ Z) ∧ ∀ x, v x = ∑ i ∈ R, E x i

def Possible (E : Hom m N) (v : Word N) (S : Finset (Fin N)) :=
  ∃ x, ∀ i ∈ S, E x i = v i

structure Shape (E : Hom m N) (l : ℕ) : Prop where
  message : ∀ Z : Finset (Fin N), 128*Z.card ≤ N → ∀ j, Reads E l Z (fun x => x j)
  coordinate : ∀ Z : Finset (Fin N), 128*Z.card ≤ N → ∀ j, Reads E l Z (fun x => E x j)
  close : ∀ v, (∀ S : Finset (Fin N), S.card ≤ l → Possible E v S) → v ∈ LinearMap.range E

theorem Shape.distance {E : Hom m N} (code : Shape E l) : Distant E := by
  intro x ne
  let Z := univ.filter fun i => E x i ≠ 0
  by_contra! small
  have thin : 128*Z.card ≤ N := small.le
  apply ne
  funext j
  obtain ⟨R,_,live,rec⟩ := code.message Z thin j
  dsimp only at rec
  rw [rec x]
  exact sum_eq_zero fun i hi => by
    by_contra nz
    exact live _ hi (mem_filter.mpr ⟨mem_univ _,nz⟩)

theorem Shape.unique {E : Hom m N} (code : Shape E l) : Function.Injective E := by
  intro x y e
  funext j
  obtain ⟨S,_,_,eq⟩ := code.message ∅ (by simp) j
  dsimp only at eq
  rw [eq x,eq y,e]

theorem Shape.room {E : Hom m N} (code : Shape E l) : m ≤ N := by
  have h := Fintype.card_le_of_injective E code.unique
  rw [words_card,words_card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

def ofBits (f : Word m → Word N) (add : ∀ x y i, f (x+y) i = f x i + f y i) :
    Hom m N where
  toFun := f
  map_add' x y := funext (add x y)
  map_smul' c x := by
    have zero : f 0 = 0 := by
      have e : f 0 + f 0 = f 0 := (funext (add 0 0)).symm.trans (congrArg f (zero_add _))
      exact add_left_cancel (e.trans (add_zero _).symm)
    have casesBit : c = 0 ∨ c = 1 := (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) c
    rcases casesBit with rfl|rfl <;> simp [zero]

end Direct.Parity
