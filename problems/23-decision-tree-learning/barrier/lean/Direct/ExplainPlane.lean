import Direct.ExplainLoads
import Direct.ExplainObstruction

/-! Local guard and suffix tests imply global marker recovery. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Plane
open Table

variable {I G L P E M : Type} [Fintype G] [Nonempty G] [Fintype L] [Nonempty L]
  [DecidableEq I] [Fintype E] [Fintype M]

/-- The base support includes all charged address bits. P indexes
the guards within one group and line. M indexes the final terms.
Local tests involve only bounded subsets of one group or one line.
The guard relation records a specified number of distinct suffix witnesses. -/
structure Local (U : Table I E) (V : Table I M) (G L P : Type)
    [Fintype G] [Fintype L] (s k : ℕ) where
  W : G → Finset I
  A : G → L → Finset I
  guard : E → G → L → P → Finset I
  u : ℕ
  v : ℕ
  q : ℕ
  groups : ∀ i, (univ.filter fun g => i ∈ W g).card ≤ 1
  lines : ∀ g i, (univ.filter fun l => i ∈ A g l).card ≤ q
  inside : ∀ g l, A g l ⊆ W g
  sizeG : s ≤ Fintype.card G * u
  sizeL : u*q ≤ Fintype.card L * v
  slot : ∀ e g l p, guard e g l p ⊆ A g l
  avoid : ∀ e g l, ∀ D ⊆ A g l, D.card ≤ v → ∃ p, Disjoint (guard e g l p) D
  finish : ∀ e g l p, ∀ D ⊆ W g, D.card ≤ u →
    ∃ T : Finset M, k ≤ T.card ∧ ∀ j ∈ T,
      V.B j ⊆ U.B e ∪ guard e g l p ∪ (W g \ D)

variable {U : Table I E} {V : Table I M} {s : ℕ}

omit [Fintype E] in
theorem Local.many {k : ℕ} (a : Local U V G L P s k) (S : Finset I) (short : S.card ≤ s)
    {e : E} (miss : Disjoint (U.B e) S) : k ≤ (V.misses S).card := by
  obtain ⟨g,l,hg,hl⟩ := locate a.W a.A a.groups a.lines a.inside a.sizeG a.sizeL S short
  obtain ⟨p,hp⟩ := a.avoid e g l (S ∩ a.A g l) inter_subset_right hl
  obtain ⟨T,big,hT⟩ := a.finish e g l p (S ∩ a.W g) inter_subset_right hg
  apply big.trans
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
  intro i hi ins
  rcases mem_union.mp (hT j hj hi) with he | off
  · rcases mem_union.mp he with h | h
    · exact disjoint_left.mp miss h ins
    exact disjoint_left.mp hp h (mem_inter.mpr ⟨ins,a.slot _ _ _ _ h⟩)
  exact (mem_sdiff.mp off).2 (mem_inter.mpr ⟨ins,(mem_sdiff.mp off).1⟩)

theorem Local.cover {B : Type} [DecidableEq B] (a : Local U V G L P s 3)
    {R : E → Finset B} {C : I → Finset B} (cost : U.Charges R C)
    (S : Finset I) (short : S.card ≤ s) (few : (V.misses S).card ≤ 2) :
    ∃ T, covers R T ∧ T.card ≤ 2*S.card := by
  have emp : U.misses S = ∅ := by
    ext e
    simp only [not_mem_empty,iff_false]
    intro he
    exact not_le_of_gt (show 2 < (V.misses S).card from
      a.many S short (e := e) (mem_filter.mp he).2) few
  simpa [emp] using cost.cover S

variable {J K : Type} [Fintype I] [Fintype J] [DecidableEq J] [Field K]

theorem Local.answer {B : Type} [DecidableEq B] (a : Local U V G L P s 3)
    {R : E → Finset B} {C : I → Finset B} (cost : U.Charges R C)
    {t : ℕ} (enough : t ≤ s) (h : V.Thin t)
    {p : Finset I → Finset J → K} {m : Map J Bool} {b : Bool}
    (low : totalBelow t p) (good : V.Accurate t p m b)
    {S : Finset I} (found : Walk.answer p S) :
    ∃ T, covers R T ∧ T.card ≤ 2*S.card ∧ T.card < 2*t := by
  obtain ⟨D,z⟩ := choose_monomial (raw p S) found.1
  have top : Top p S D := ⟨z,found.2⟩
  have sh : S.card + D.card < t := lt_of_not_ge (fun e => z.1 (low _ _ e))
  obtain ⟨T,hit,small⟩ := a.cover cost S (by omega) (h.two top sh good)
  exact ⟨T,hit,small,by omega⟩

end Plane

end Direct.Explain
