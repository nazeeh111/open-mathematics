import Direct.CompareLeaf

/-! On the lower endpoint of a pivotal edge, the single leaf address encodes every dominator. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

def atBit (x : Input I) (j : I) (b : Bool) := Function.update x j b
def support (x : Input I) [Fintype I] := univ.filter fun i => x i

variable [Fintype I]

theorem as_set {t : DT I} {f : Labels I} (h : realizes t f) (x : Input I) :
    t.run x = true ↔ f (support x) := by
  have e : favorable true (support x) = x := by
    funext i
    cases v : x i <;> simp [favorable,support,v]
  have a := h (support x)
  rw [e] at a
  exact a

omit [Fintype I] in
/-- The assignment that uses a changed bit lies in the box spanned
by the two inputs, if the new value can be read on one of them. -/
theorem adjust (x y : Input I) (i : I) (b : Bool) (has : y i = b) :
    between x y (atBit x i b) := by
  intro t ht
  by_cases e : t = i
  · subst t
    exact (Function.update_self _ _ _).trans (ht.trans has).symm
  exact Function.update_of_ne e _ _

theorem exchange {t : DT I} {f : Labels I} (h : realizes t f)
    {i j : I} (lt : wins f i j) {x : Input I}
    (xi : x i = false) (xj : x j = true) (yes : t.run x = true) :
    t.run (atBit (atBit x i true) j false) = true := by
  have ne : i ≠ j := fun e => by subst i;rw [xi] at xj;contradiction
  have a := lt (support x) (by simp [support,xj]) (by simp [support,xi])
    ((as_set h x).mp yes)
  have eq : support (atBit (atBit x i true) j false) =
      insert i ((support x).erase j) := by
    ext k
    by_cases ki : k = i
    · simp [ki,support,atBit,ne]
    by_cases kj : k = j
    · simp [kj,support,atBit,Ne.symm ne]
    simp [support,atBit,ki,kj]
  exact (as_set h _).mpr (eq.symm ▸ a)

def edge (t : DT I) (j : I) (x : Input I) : Prop :=
  x j = false ∧ t.run x = false ∧ t.run (atBit x j true) = true

omit [Fintype I] in
theorem toggle_back {i j : I} {x : Input I} (ne : i ≠ j) (xj : x j = false) :
    atBit (atBit (atBit x j true) i true) j false = atBit x i true := by
  funext k
  by_cases eq : k = j
  · subst k
    simp [atBit,xj,Ne.symm ne]
  by_cases ki : k = i
  · subst k
    simp [atBit,ne]
  simp [atBit,eq,ki]

theorem fixed {t : DT I} {f : Labels I} (h : realizes t f)
    {i j : I} (dom : wins f i j) {x y : Input I} (ex : edge t j x)
    (xy : x i = false) (yy : y i = true)
    (lo : addr x t = addr y t) : False := by
  have ne : i ≠ j := by
    rintro rfl
    have z := (addr_run lo (adjust x y _ _ yy)).1
    rw [ex.2.1,ex.2.2] at z
    contradiction
  have z := exchange (x := atBit x j true) h dom
    (by simp [atBit,ne,xy]) (by simp [atBit]) ex.2.2
  rw [toggle_back ne ex.1] at z
  have v := (addr_run lo (adjust x y _ _ yy)).1
  rw [ex.2.1,z] at v
  contradiction

end Direct.Compare
