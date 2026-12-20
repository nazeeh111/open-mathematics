import Direct.AnchorTail

/-! A joint event for all sets of distinct probes using one fair response table. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I : Type} [DecidableEq I]

/-- Flip precisely the probed bits with true responses. -/
def atZero (a y : Input I) (E : Finset I) : Input I :=
  fun i => if i ∈ E ∧ y i then !(a i) else a i

/-- No zero certificate in fewer than d *additional* coordinates. -/
def difficult (t : UniformBarrier.Tree I) (d : ℕ) (a y : Input I)
    (E : Finset I) : Prop :=
  ∀ D : Finset I, Disjoint D E → D.card < d →
    ∃ z, Agrees (E ∪ D) z (atZero a y E) ∧ t.run z ≠ t.run (atZero a y E)

/-- All stages of all procedures using the common table of fresh responses. -/
def reachable (t : UniformBarrier.Tree I) (d : ℕ) (w : sample I) :=
  ∃ E, difficult t d w.1 w.2 E

theorem left_free {t : UniformBarrier.Tree I} {d : ℕ} {a y : Input I}
    {E : Finset I} (h : difficult t d a y E) :
    d ≤ (t.tested (atZero a y E) \ E).card := by
  by_contra! bad
  obtain ⟨z,hz,hn⟩ := h _ sdiff_disjoint bad
  apply hn
  apply (follow t (atZero a y E) z ?_).1
  intro i hi
  apply hz
  by_cases m : i ∈ E
  · exact mem_union_left _ m
  exact mem_union_right _ (mem_sdiff.mpr ⟨hi,m⟩)

variable [Fintype I]

theorem reach_path (t : UniformBarrier.Tree I) (d : ℕ) (w : sample I)
    (h : reachable t d w) :
    ∃ p ∈ paths t, hits p.1 p.2 (ones I) d w := by
  obtain ⟨E,hE⟩ := h
  let z := atZero w.1 w.2 E
  let S := t.tested z
  refine ⟨view t z,mem_image_of_mem _ (mem_univ z),?_⟩
  change hits S (mark S z) (ones I) d w
  constructor
  · apply (left_free hE).trans
    apply card_le_card
    intro j hj
    change j ∈ S \ E at hj
    obtain ⟨hs,he⟩ := mem_sdiff.mp hj
    exact mem_filter.mpr ⟨hs,by simp [mark,hs,z,atZero,he]⟩
  intro j hj
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
  change w.2 j = true
  by_contra hy
  apply hn
  exact mem_filter.mpr ⟨hs,by simp [mark,hs,z,atZero,hy]⟩

theorem adaptive (t : UniformBarrier.Tree I) (d : ℕ) :
    ratMass (reachable t d) ≤ ∑ p ∈ paths t, tailAt p.1.card d :=
  path_union t _ d Prod.snd (fun _ => ones I) (reach_path t d)

theorem adaptive_exp (t : UniformBarrier.Tree I) (d : ℕ) :
    ratMass (reachable t d) ≤ (t.leaves : ℚ)*(2/3 : ℚ)^d :=
  (adaptive t d).trans (paths_exp _ _)

end Direct.Anchor
