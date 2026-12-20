import Direct.AnchorReach
import Direct.AnchorPoint
import Direct.AnchorScore

/-! A fixed number of fresh probes, chosen after seeing the anchor. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I : Type} [DecidableEq I]

def chain : List I → UniformBarrier.Tree I
  | [] => .leaf true
  | i :: l => .ask i (.leaf false) (chain l)

omit [DecidableEq I] in
theorem chain_value (l : List I) (x : Input I) :
    (chain l).run x = true ↔ ∀ i ∈ l, x i = true := by
  induction l with
  | nil => simp [chain,UniformBarrier.Tree.run]
  | cons i l ih =>
    cases q : x i <;> simp [chain,UniformBarrier.Tree.run,q,ih]

omit [DecidableEq I] in
theorem chain_size (l : List I) : (chain l).leaves = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [chain,UniformBarrier.Tree.leaves,ih,List.length_cons]
    omega

/-- A set picked from the anchor alone. Use a fixed fallback of the same size. -/
def batch (S R : Finset I) (a : Input I) : Finset I :=
  let Z := S \ marks S (ones I) a
  if Z.card = R.card then Z else R

theorem batch_size (S R : Finset I) (a : Input I) : (batch S R a).card = R.card := by
  unfold batch
  dsimp
  split <;> simp_all

theorem and_zero {S E : Finset I} {a y : Input I} (he : E = S \ marks S (ones I) a)
    (ok : Agrees E y (ones I)) : Agrees S (atZero a y E) (ones I) := by
  intro i hi
  by_cases h : a i = true
  · have hm : i ∉ E := by simp [he,marks,ones,hi,h]
    simp [atZero,hm,h,ones]
  have hm : i ∈ E := by simp [he,marks,ones,hi,h]
  have e : y i = true := ok i hm
  simp [atZero,hm,e,ones,h]

theorem and_difficult {S E : Finset I} {a y : Input I}
    (ok : Agrees S (atZero a y E) (ones I)) {d : ℕ} (size : d ≤ (S \ E).card) :
    difficult (chain S.toList) d a y E := by
  intro D _ small
  have out : ¬ S \ E ⊆ D := fun h => (not_le.mpr small) (size.trans (card_le_card h))
  obtain ⟨i,hi,hd⟩ := not_subset.mp out
  obtain ⟨hs,he⟩ := mem_sdiff.mp hi
  let z : Input I := fun j => if j = i then false else atZero a y E j
  refine ⟨z,?_,?_⟩
  · intro j hj
    have ne : j ≠ i := by rintro rfl; simp [he,hd] at hj
    simp [z,ne]
  have pos : (chain S.toList).run (atZero a y E) = true := by
    apply (chain_value _ _).mpr
    exact fun j hj => ok j (mem_toList.mp hj)
  intro eq
  have bad := (chain_value _ _).mp (eq.trans pos) i (mem_toList.mpr hs)
  simp [z] at bad

theorem and_hit {S R : Finset I} {d : ℕ} {w : sample I}
    (cap : d + R.card = S.card)
    (h : point S (ones I) (ones I) d w) :
    difficult (chain S.toList) d w.1 w.2 (batch S R w.1) := by
  let Z := S \ marks S (ones I) w.1
  have sub : marks S (ones I) w.1 ⊆ S := filter_subset _ _
  have z : Z.card = R.card := by
    have e := card_sdiff_add_card_eq_card sub
    change Z.card + _ = _ at e
    rw [h.1] at e
    omega
  have eq : batch S R w.1 = Z := if_pos z
  rw [eq]
  apply and_difficult (and_zero rfl h.2)
  have subz : Z ⊆ S := sdiff_subset
  have e := card_sdiff_add_card_eq_card subz
  change d ≤ (S \ Z).card
  omega

variable [Fintype I]

theorem and_tail (S R : Finset I) (d : ℕ) (cap : d + R.card = S.card) :
    level S.card d ≤ ratMass (fun w =>
      difficult (chain S.toList) d w.1 w.2 (batch S R w.1)) := by
  rw [← point_mass S (ones I) (ones I) d]
  exact mass_le fun _ e => and_hit cap e

end Direct.Anchor
