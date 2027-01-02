import Direct.SectionSkipBatch

/-!
# One comparison step with overlapping groups

The actual face F and the virtual face V are independent records. The
latter has priority inside the simulation. Thus a real question may
still be asked after its answer has been supplied virtually, even if
the real reply contradicts the virtual one.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

variable {I J : Type} {F V : Face I} {K R S : Finset I}

/-- Run a logical tree with its gates evaluated on the same virtual input. -/
def simulate (G : J → Input I → Bool) (t : DT J) (V : Face I) : Input I → Bool :=
  fun x => t.run (fun j => G j (write V x))

/-- Each gate is determined by its group. There is no disjointness
requirement on the groups. -/
def Uses (B : J → Finset I) (G : J → Input I → Bool) : Prop :=
  ∀ j x y, Agrees (B j) x y → G j x = G j y

/-- The virtual face or the real face supplies each answer in K. -/
def Resolved (F V : Face I) (K : Finset I) : Prop :=
  ∀ i ∈ K, V i = none → F i ≠ none

theorem Resolved.same (h : Resolved F V K) (x y : Input I) :
    Agrees K (write V (write F x)) (write V (write F y)) := by
  intro i hi
  cases a : V i with
  | some v => simp [write, a]
  | none =>
    cases c : F i with
    | some v => simp [write, a, c]
    | none => exact (h i hi a c).elim

variable {B : J → Finset I} {G : J → Input I → Bool} {j : J}

/-- The simulated child depends only on the two records once the
current group is resolved. -/
theorem Resolved.child (h : Resolved F V (B j)) (uses : Uses B G) (l r : DT J) :
    ∃ v : Bool, rest (simulate G (.ask j l r) V) F =
      rest (simulate G (if v then r else l) V) F := by
  let y : Input I := fun _ => false
  let v := G j (write V (write F y))
  refine ⟨v, ?_⟩
  funext x
  have e : G j (write V (write F x)) = v := uses j _ _ (h.same x y)
  simp only [rest, simulate, Tree.run, e]
  cases v <;> rfl

variable [DecidableEq I]

/-- Skip only positions that have neither record yet and that are absent
from the current real batch. -/
def skipped (F V : Face I) (K R : Finset I) : Finset I :=
  K.filter fun i => F i = none ∧ V i = none ∧ i ∉ R

theorem resolved_assign (F V : Face I) (K R : Finset I) (w x : Input I) :
    Resolved (assign F R x) (assign V (skipped F V K R) w) K := by
  intro i hi hv hf
  have h : F i = none ∧ i ∉ R := by
    by_cases a : i ∈ R
    · simp [assign, a] at hf
    exact ⟨by simpa [assign, a] using hf, a⟩
  have notSkipped : i ∉ skipped F V K R := by
    intro mem
    simp [assign, mem] at hv
  have v : V i = none := by simpa [assign, notSkipped] using hv
  exact notSkipped (mem_filter.mpr ⟨hi, h.1, v, h.2⟩)

theorem simulate_assign (G : J → Input I → Bool) (t : DT J)
    (free : ∀ i ∈ S, V i = none) (w : Input I) :
    simulate G t (assign V S w) = virtualize S w (simulate G t V) := by
  funext x
  have eq : write (assign V S w) x = write V (overwrite S x (fun j => w j)) := by
    funext i
    by_cases h : i ∈ S
    · simp [write, assign, overwrite, h, free i h]
    simp [write, assign, overwrite, h]
  simp only [virtualize, simulate, eq]

variable [Fintype I]

/-- One choice of virtual word works simultaneously for all real
replies. Its loss guarantee is on the actual face before the batch.
The only influences used are those of f on that same face. -/
theorem step (uses : Uses B G) (f : Input I → Bool) (V : Face I)
    (l r : DT J) {θ : ℚ} {b : ℕ} (rate : 0 ≤ θ) (small : (B j).card ≤ b)
    (low : ∀ i ∈ B j, F i = none → i ∉ R → influence f F i ≤ θ) :
    ∃ w, let W := assign V (skipped F V (B j) R) w
         Under V W ∧
         loss f F (simulate G (.ask j l r) W) ≤
           loss f F (simulate G (.ask j l r) V) + b * θ / 2 ∧
         ∀ x, ∃ v : Bool, rest (simulate G (.ask j l r) W) (assign F R x) =
           rest (simulate G (if v then r else l) W) (assign F R x) := by
  let S := skipped F V (B j) R
  have fresh : ∀ i ∈ S, F i = none := fun _ h => (mem_filter.mp h).2.1
  have new : ∀ i ∈ S, V i = none := fun _ h => (mem_filter.mp h).2.2.1
  have few : S.card ≤ b := (card_filter_le _ _).trans small
  have cheap : ∀ i ∈ S, influence f F i ≤ θ := by
    intro i hi
    obtain ⟨mem, free, _, miss⟩ := mem_filter.mp hi
    exact low i mem free miss
  obtain ⟨w, cost⟩ := low_word f (simulate G (.ask j l r) V) rate few fresh cheap
  refine ⟨w, assign_under new w, ?_, fun x => (resolved_assign _ _ _ _ _ x).child uses l r⟩
  rw [simulate_assign _ _ new]
  exact cost

end Direct.Section.Skip
