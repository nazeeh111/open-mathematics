import GTZ.Result

/-!
The action supplied by the score calculation is a permutation of 20
labels. This file exhibits its action on the nine individual entries as
a row and column relabelling, with possible transposition.
-/
noncomputable section
namespace GTZ
open Matrix

namespace Motion

def Unsigned (g : Motion) : Prop :=
  ∀ (p : Vector20) (k : Index), entry k 0 = -25 → g.act p k = p (g.e k)

theorem Unsigned.thenDo {g h : Motion} (a : Unsigned g) (b : Unsigned h) :
    Unsigned (g.thenDo h) :=
  fun p k hk =>
    have he : entry (h.e k) 0 = -25 :=
      (congrArg (entry (h.e k)) h.fix.symm).trans ((h.coeff k 0).trans hk)
    (b (g.act p) k hk).trans (a p _ he)

theorem plain : Unsigned refl := fun _ _ _ => rfl
theorem transposed : Unsigned turn := fun _ _ _ => rfl

private theorem r12 : ∀ k, entry k 0 = -25 → row12Sign k = false := by decide +kernel
private theorem r23 : ∀ k, entry k 0 = -25 → row23Sign k = false := by decide +kernel

theorem plain12 : Unsigned row12 :=
  fun p k h => show actOn row12Index row12Sign p k = p (row12Index k) by
    simp only [actOn,r12 k h,Bool.false_eq_true,if_false]
theorem plain23 : Unsigned row23 :=
  fun p k h => show actOn row23Index row23Sign p k = p (row23Index k) by
    simp only [actOn,r23 k h,Bool.false_eq_true,if_false]
theorem plain13 : Unsigned row13 := (plain12.thenDo plain23).thenDo plain12
theorem column12 : Unsigned col12 := (transposed.thenDo plain12).thenDo transposed
theorem column13 : Unsigned col13 := (transposed.thenDo plain13).thenDo transposed
theorem column23 : Unsigned col23 := (transposed.thenDo plain23).thenDo transposed

theorem front_unsigned (i j : Fin 3) : Unsigned (Shape.front i j) := by
  unfold Shape.front
  apply Unsigned.thenDo
  · split
    · exact plain
    · split
      · exact plain12
      · exact plain13
  · split
    · exact plain
    · split
      · exact column12
      · exact column13

end Motion

namespace Axes
open Motion

def move (f : Bool) (i : Fin 3) : Equiv.Perm (Fin 3) :=
  let e := if f then Equiv.swap (1 : Fin 3) 2 else Equiv.refl _
  e.trans (Equiv.swap 0 i)

def rp (s : Axes) := move (if s.transpose then s.swapCols else s.swapRows) s.originRow
def cp (s : Axes) := move (if s.transpose then s.swapRows else s.swapCols) s.originCol

theorem unsigned (s : Axes) : Unsigned s.motion :=
  have a : Unsigned (orient s.originRow s.originCol s.transpose) := by
    unfold orient
    split
    next => exact (front_unsigned _ _).thenDo transposed
    next => exact front_unsigned _ _
  have b : Unsigned (if s.swapCols then
        (orient s.originRow s.originCol s.transpose).thenDo col23
      else orient s.originRow s.originCol s.transpose) := by
    split
    next => exact a.thenDo column23
    next => exact a
  by
    simp only [motion]
    split
    next => exact b.thenDo plain23
    next => exact b

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem base_entry : ∀ i j, entry (ix i j) 0 = -25 := by decide +kernel

abbrev Verify (s : Axes) : Prop :=
  ∀ i j, s.motion.e (ix i j) =
    if s.transpose then ix (s.rp j) (s.cp i) else ix (s.rp i) (s.cp j)

theorem index_rule : ∀ (i j : Fin 3) (t r c : Bool), Verify ⟨i,j,t,r,c⟩ := by
  decide +kernel

theorem image (s : Axes) (X : Mat) (i j : Fin 3) :
    s.motion.act (signed X) (ix i j) =
      if s.transpose then X (s.rp j) (s.cp i) else X (s.rp i) (s.cp j) :=
  have a : Verify s := index_rule s.originRow s.originCol s.transpose s.swapRows s.swapCols
  have val : ∀ x y, signed X (ix x y) = X x y :=
    fun x y => congrArg (fun A : Mat => A x y) (block_signed X)
  by rw [s.unsigned _ _ (base_entry i j),a i j,apply_ite (signed X),val,val]

end Axes
end GTZ
