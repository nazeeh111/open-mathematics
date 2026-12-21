import Direct.BandPolynomial
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Swap comparisons form a preorder in either polarity. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

abbrev Labels (I : Type) := Finset I → Prop
abbrev ListOf (I : Type) := Finset (Finset I)

def wins (f : Labels I) (i j : I) : Prop :=
  ∀ x, j ∈ x → i ∉ x → f x → f (insert i (x.erase j))

def dual [Fintype I] (f : Labels I) (x : Finset I) : Prop := ¬f (univ \ x)

theorem self_win (f : Labels I) (i : I) : wins f i i :=
  fun _ h no => (no h).elim

theorem pass_win {f : Labels I} {i j k : I} (a : wins f i j) (b : wins f j k) :
    wins f i k := by
  intro x hk ni h
  by_cases p : j ∈ x
  · by_cases e : j = k
    · exact e ▸ a x p ni h
    have ij : i ≠ j := fun s => ni (s.symm ▸ p)
    have e1 := a x p ni h
    have e2 := b _ (show k ∈ insert i (x.erase j) by simp [Ne.symm e,hk])
      (by simp [Ne.symm ij]) e1
    have same : insert j ((insert i (x.erase j)).erase k) = insert i (x.erase k) := by
      have ik : i ≠ k := by rintro rfl;exact ni hk
      ext t
      by_cases tj : t = j
      · simp [tj,p,e]
      by_cases ti : t = i
      · simp [ti,ik]
      simp [tj,ti,and_comm]
    rwa [same] at e2
  by_cases e : i = j
  · subst i
    exact b x hk p h
  have e1 := b x hk p h
  have e2 := a _ (mem_insert_self _ _) (by simp [e,ni]) e1
  rwa [erase_insert (by simp [p])] at e2

variable [Fintype I]

theorem dual_win {f : Labels I} {i j : I} (h : wins f i j) : wins (dual f) i j := by
  intro x hj hi no start
  have ne : i ≠ j := by rintro rfl;exact hi hj
  have p := h _ (show j ∈ univ \ insert i (x.erase j) by simp [Ne.symm ne])
    (by simp) start
  have e : insert i ((univ \ insert i (x.erase j)).erase j) = univ \ x := by
    ext t
    by_cases a : t = i
    · simp [a,hi]
    by_cases b : t = j
    · simp [b,hj,Ne.symm ne]
    simp [a,b]
  exact no (e ▸ p)

theorem polarity_invariant {f : Labels I} {i j : I} : wins (dual f) i j ↔ wins f i j := by
  have invol : dual (dual f) = f := by
    funext x
    apply propext
    simp [dual]
  exact ⟨fun h => invol ▸ dual_win h,dual_win⟩

end Direct.Compare
