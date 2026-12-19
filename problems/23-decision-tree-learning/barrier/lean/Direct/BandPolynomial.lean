import Barrier.Cube
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! High coefficients of the unique multilinear polynomial on a Boolean cube. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I K : Type} [Field K]

abbrev Map (I K : Type) := Finset I → K

/-- An input is given by its true coordinates. -/
def cf (f : Map I K) (S : Finset I) : K :=
  ∑ X ∈ S.powerset, (-1:K)^(S.card-X.card) * f X

def Below (k : ℕ) (f : Map I K) : Prop :=
  ∀ S : Finset I, k ≤ S.card → cf f S = 0

def Same (k : ℕ) (f g : Map I K) : Prop :=
  ∀ S : Finset I, k ≤ S.card → cf f S = cf g S

def Active (k : ℕ) (f : Map I K) (i : I) : Prop :=
  ∃ S : Finset I, k ≤ S.card ∧ i ∈ S ∧ cf f S ≠ 0

def Legal (H : ℕ) (f : Map I K) (i : I) : Prop :=
  ∃ S : Finset I, i ∈ S ∧ cf f S ≠ 0 ∧ ∀ T, cf f T ≠ 0 → T.card ≤ H*S.card

variable [DecidableEq I] {k H : ℕ} {f g : Map I K} {i : I} {S : Finset I}

def setBit (i : I) (b : Bool) (x : Finset I) :=
  if b then insert i x else x.erase i

def pin (f : Map I K) (i : I) (b : Bool) : Map I K :=
  fun x => f (setBit i b x)

theorem pin_out (hi : i ∉ S) :
    cf (pin f i false) S = cf f S := by
  apply sum_congr rfl
  intro X hX
  have hx : i ∉ X := fun p => hi (mem_powerset.mp hX p)
  simp [pin,setBit,erase_eq_of_not_mem hx]

theorem link (f : Map I K) (hi : i ∉ S) :
    cf f (insert i S) = cf (pin f i true) S - cf f S := by
  unfold cf
  rw [sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib,add_comm,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro X hX
  have sub := mem_powerset.mp hX
  have hx : i ∉ X := fun p => hi (sub p)
  have le := card_le_card sub
  rw [card_insert_of_not_mem hi,card_insert_of_not_mem hx,
    show S.card+1-X.card = S.card-X.card+1 by omega,
    show S.card+1-(X.card+1) = S.card-X.card by omega,pow_succ]
  simp [pin,setBit,add_comm]

theorem pin_in (b : Bool) (hi : i ∈ S) :
    cf (pin f i b) S = 0 := by
  have e := link (pin f i b) (not_mem_erase i S)
  rw [insert_erase hi] at e
  have eq : pin (pin f i b) i true = pin f i b := by
    funext x
    cases b <;> simp [pin,setBit]
  rw [e,eq,sub_self]

/-- This gives the actual multilinear representation over every field. -/
theorem inversion (f : Map I K) (X : Finset I) :
    ∑ S ∈ X.powerset, cf f S = f X := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp [cf]
  | @insert i X h ih =>
    rw [sum_powerset_insert h,← sum_add_distrib]
    apply Eq.trans _ (ih (pin f i true))
    refine sum_congr rfl ?_
    intro S hs
    have hi : i ∉ S := fun p => h (mem_powerset.mp hs p)
    rw [link f hi]
    ring

omit [DecidableEq I] in
theorem constant_below (v : K) (hk : 0 < k) :
    Below k (fun _ : Finset I => v) := by
  classical
  intro S h
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le hk h)
  exact pin_in (f := fun _ => v) false hi

theorem flat (h : Below 1 f) (x : Finset I) : f x = f ∅ := by
  rw [← inversion f x,sum_eq_single ∅]
  · simp [cf]
  · intro y _ hy
    exact h y (card_pos.mpr (nonempty_iff_ne_empty.mpr hy))
  simp

theorem Same.pin_both (h : Same k f g) (i : I) (b : Bool) :
    Same k (pin f i b) (pin g i b) := by
  intro S hs
  by_cases hi : i ∈ S
  · rw [pin_in b hi,pin_in b hi]
  cases b
  · rw [pin_out hi,pin_out hi,h S hs]
  have a := h (insert i S) (by rw [card_insert_of_not_mem hi]; omega)
  rw [link f hi,link g hi,h S hs] at a
  exact sub_left_inj.mp a

theorem Same.omit_test (h : Same k f g) (miss : ¬ Active k f i) :
    Same k f (pin g i false) := by
  intro S hs
  by_cases hi : i ∈ S
  · rw [pin_in false hi]
    exact Classical.byContradiction fun ne => miss ⟨S,hs,hi,ne⟩
  rw [pin_out hi,h S hs]

theorem Below.condition (h : Below k f) (i : I) (b : Bool) : Below k (pin f i b) := by
  intro S hs
  by_cases hi : i ∈ S
  · exact pin_in b hi
  cases b
  · rw [pin_out hi,h S hs]
  have a := h (insert i S) (by rw [card_insert_of_not_mem hi]; omega)
  rw [link f hi,h S hs,sub_zero] at a
  exact a

omit [DecidableEq I] in
theorem allow (small : Below (H*k) f) (live : Active k f i) : Legal H f i := by
  obtain ⟨S,hk,hi,hc⟩ := live
  refine ⟨S,hi,hc,?_⟩
  intro T hT
  exact le_trans (le_of_lt (lt_of_not_ge fun p => hT (small T p)))
    (Nat.mul_le_mul_left _ hk)

end Direct.Band
