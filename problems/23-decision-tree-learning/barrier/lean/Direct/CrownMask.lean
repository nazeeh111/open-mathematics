import Direct.CrownInit

/-! A one-bit change of active slices and a minimum disagreeing mask both force new coordinates. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {S M D : Finset I}
  {f : Fb I} {x y z u : Input I} {b : Bool}

def needed (f : Fb I) (S : Finset I) (k : I) : Prop :=
  k ∉ S ∧ ∀ M, S ⊆ M → moduleOn f M → k ∈ M

theorem edge_forced {k : I} (a : live (slice f S y)) (c : live (slice f S z))
    (diff : slice f S y u ≠ slice f S z u) (off : ∀ i, i ≠ k → y i = z i) :
    needed f S k := by
  constructor
  · intro ks
    apply diff
    apply congrArg f
    ext i
    by_cases h : i ∈ S
    · simp [splice,h]
    have ne : i ≠ k := by rintro rfl; exact h ks
    simp [splice,h,off i ne]
  intro M sub ok
  by_contra out
  have eq := block_agree sub ok a c (fun i hi _ => off i (by rintro rfl; exact out hi))
  exact diff (congrFun eq u)

def marked (f : Fb I) (S : Finset I) (y z u : Input I) (b : Bool)
    (D : Finset I) : Prop :=
  live (slice f S (splice D y z)) ∧ slice f S (splice D y z) u ≠ b

theorem mask_forced (base : live (slice f S z)) (hit : marked f S y z u b D)
    (least : ∀ R, R ⊆ D → marked f S y z u b R → D ⊆ R) :
    ∀ k ∈ D, needed f S k := by
  intro k kd
  constructor
  · intro ks
    have eq : slice f S (splice (D.erase k) y z) = slice f S (splice D y z) := by
      funext w
      apply congrArg f
      ext i
      by_cases e : i = k
      · simp [splice,e,ks]
      simp [splice,e]
    have good : marked f S y z u b (D.erase k) := by
      unfold marked
      rw [eq]
      exact hit
    exact (mem_erase.mp (least _ (erase_subset _ _) good kd)).1 rfl
  intro M sub ok
  have eq : splice (D ∩ M) y z = splice M (splice D y z) z := by
    ext i
    by_cases p : i ∈ M <;> simp [p,splice]
  have good : marked f S y z u b (D ∩ M) := by
    unfold marked
    rw [eq, block_restore sub ok hit.1 base]
    exact hit
  exact (mem_inter.mp (least _ inter_subset_left good kd)).2

end Direct.Crown
