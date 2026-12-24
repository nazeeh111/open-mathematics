import Direct.BandPolynomial
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Nonconstant slices of a genuine module. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

abbrev Fb (I : Type) := Input I → Bool

def splice (S : Finset I) (x y : Input I) : Input I :=
  fun k => if k ∈ S then x k else y k

def slice (f : Fb I) (S : Finset I) (y : Input I) : Fb I :=
  fun x => f (splice S x y)

def live (f : Fb I) : Prop := ∃ x y, f x ≠ f y

def moduleOn (f : Fb I) (M : Finset I) : Prop :=
  ∀ a b, live (slice f M a) → live (slice f M b) → slice f M a = slice f M b

variable {S M A : Finset I} {x y z u : Input I} {f : Fb I}

theorem splice_nest (sub : S ⊆ M) (x y z : Input I) :
    splice M (splice S x y) z = splice S x (splice M y z) := by
  ext k
  by_cases h : k ∈ S
  · simp [splice,h,sub h]
  simp [splice,h]

theorem slice_live (sub : S ⊆ M) (p : live (slice f S y)) :
    live (slice f M y) := by
  obtain ⟨a,b,h⟩ := p
  refine ⟨splice S a y, splice S b y, ?_⟩
  have e : splice M y y = y := by ext k; simp [splice]
  simpa only [slice,splice_nest sub,e] using
    (show f (splice S a y) ≠ f (splice S b y) from h)

theorem block_restore (sub : S ⊆ M) (ok : moduleOn f M)
    (a : live (slice f S y)) (b : live (slice f S z)) :
    slice f S (splice M y z) = slice f S y := by
  funext w
  have h := ok z y (slice_live sub b) (slice_live sub a)
  have e : splice M y y = y := by ext k; simp [splice]
  simpa only [slice, splice_nest sub, e] using congrFun h (splice S w y)

theorem block_agree (sub : S ⊆ M) (ok : moduleOn f M)
    (a : live (slice f S y)) (b : live (slice f S z))
    (agree : ∀ i ∈ M, i ∉ S → y i = z i) :
    slice f S y = slice f S z := by
  rw [← block_restore sub ok a b]
  funext w
  apply congrArg f
  ext k
  by_cases ks : k ∈ S
  · simp [splice,ks]
  by_cases km : k ∈ M
  · simp [splice,ks,km,agree k km ks]
  simp [splice,ks,km]

end Direct.Crown
