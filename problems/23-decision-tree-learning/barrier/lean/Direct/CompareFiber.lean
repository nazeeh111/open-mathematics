import Direct.CompareEdge

/-! Each pair of leaves can see edges in a single direction. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

def samePair (t : DT I) (j k : I) (x y : Input I) :=
  addr x t = addr y t ∧ addr (atBit x j true) t = addr (atBit y k true) t

/-- An opposite-label pair of leaves determines the direction of every
edge it sees.  Otherwise the two subcubes would meet. -/
theorem direction {t : DT I} {j k : I} {x y : Input I}
    (hx : edge t j x) (h : samePair t j k x y) : j = k := by
  by_contra ne
  let z := atBit x j (y j)
  have m : between (atBit x j true) (atBit y k true) z := by
    intro i a
    by_cases ij : i = j
    · subst i
      simpa [z,atBit,ne] using a.symm
    simp [z,atBit,ij]
  have l := (addr_run h.1 (adjust x y j _ rfl)).1
  have r := (addr_run h.2 m).1
  have e := l.trans r.symm
  rw [hx.2.1,hx.2.2] at e
  contradiction

theorem samePair.symm {t : DT I} {j k : I} {x y : Input I}
    (h : samePair t j k x y) : samePair t k j y x :=
  ⟨h.1.symm,h.2.symm⟩

def changes (t : DT I) (j : I) (x : Input I) (i : I) :=
  ¬ edge t j (atBit x i (!(x i)))

theorem change_self {t : DT I} {j : I} {x : Input I} (hx : edge t j x) :
    changes t j x j := by
  intro a
  have e := a.1
  simp [atBit,hx.1] at e

/-- A coordinate on which one of the two values can cease to be pivotal
is fixed throughout the whole fiber. -/
theorem fiber_fixed {t : DT I} {j i : I} {x y : Input I} (hx : edge t j x)
    (hy : edge t j y) (h : samePair t j j x y) (a : changes t j x i) :
    x i = y i := by
  by_cases ij : i = j
  · subst i
    exact hx.1.trans hy.1.symm
  by_contra diff
  have val : y i = !(x i) := by
    cases b : x i <;> cases c : y i <;> simp [b,c] at diff ⊢
  apply a
  refine ⟨by simp [atBit,Ne.symm ij,hx.1],?_,?_⟩
  · exact (addr_run h.1 (adjust x y i _ val)).1.symm.trans hx.2.1
  have m : between (atBit x j true) (atBit y j true)
      (atBit (atBit x i (!(x i))) j true) := by
    intro k u
    by_cases kj : k = j
    · subst k
      simp [atBit]
    by_cases ki : k = i
    · subst k
      simp [atBit,ij] at u
      exact (diff u).elim
    simp [atBit,kj,ki]
  exact (addr_run h.2 m).1.symm.trans hx.2.2

end Direct.Compare
