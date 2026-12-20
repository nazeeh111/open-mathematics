import Direct.AnchorWin

/-! One adaptive procedure succeeds whenever an eligible one-path exists. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I]

def followsOne (t : DT I) (a y z : Input I) (d : ℕ) :=
  t.run z = true ∧ hits (t.tested z) z (ones I) d (a,y)

theorem away {a y z : Input I} {i : I} {S : Finset I} {d : ℕ}
    (h : hits (insert i S) z (ones I) d (a,y)) :
    hits S z (ones I) (d-1) (a,y) := by
  constructor
  · have sub : marks (insert i S) z a ⊆ insert i (marks S z a) := by
      intro j hj
      obtain ⟨hm,e⟩ := mem_filter.mp hj
      exact mem_insert.mpr ((mem_insert.mp hm).imp_right fun hs => mem_filter.mpr ⟨hs,e⟩)
    have hi := (h.1.trans (card_le_card sub)).trans (card_insert_le _ _)
    change d ≤ (marks S z a).card + 1 at hi
    change d - 1 ≤ (marks S z a).card
    omega
  intro j hj
  obtain ⟨hs,miss⟩ := mem_sdiff.mp hj
  apply h.2
  exact mem_sdiff.mpr ⟨mem_insert_of_mem hs,fun hm =>
    miss (mem_filter.mpr ⟨hs,(mem_filter.mp hm).2⟩)⟩

theorem across {a y z : Input I} {i : I} {S : Finset I} {d : ℕ}
    (h : hits (insert i S) z (ones I) d (a,y)) (miss : a i ≠ z i) :
    y i = true ∧ hits S z (ones I) d (a,y) := by
  have e : marks (insert i S) z a = marks S z a := by
    simp [marks,filter_insert,miss]
  refine ⟨h.2 i (mem_sdiff.mpr ⟨mem_insert_self _ _,?_⟩),?_,(away h).2⟩
  · exact fun m => miss (mem_filter.mp m).2
  simpa only [e] using h.1

def completeAt (t : DT I) (a y z : Input I) (d : ℕ) :=
  followsOne t a y z d → (search a t d).run y = true

theorem combine {i : I} {l r : DT I} {a y z : Input I} {d : ℕ}
    (hl : completeAt l a y z (d-1)) (hr : completeAt r a y z d) :
    completeAt (orient i (a i) l r) a y z d := by
  have e : (orient i (a i) l r).tested z =
      insert i (if z i = a i then l.tested z else r.tested z) := by
    cases qa : a i <;> cases qz : z i <;> simp [orient,UniformBarrier.Tree.tested,qa,qz]
  rintro ⟨hval,hpath⟩
  rw [e] at hpath
  rw [orient_run] at hval
  rw [search_rule,attempt,retry_run,Bool.or_eq_true]
  by_cases h : z i = a i
  · rw [if_pos h] at hpath hval
    exact .inl (hl ⟨hval,away hpath⟩)
  rw [if_neg h] at hpath hval
  obtain ⟨bit,path⟩ := across hpath (Ne.symm h)
  right
  simpa [UniformBarrier.Tree.run,bit] using hr ⟨hval,path⟩

theorem complete (t : DT I) (a y z : Input I) (d : ℕ) : completeAt t a y z d := by
  induction t generalizing d with
  | leaf b =>
    rintro ⟨good,h⟩
    have z0 : d = 0 := by
      simpa [UniformBarrier.Tree.tested,marks] using h.1
    simpa [search,z0,UniformBarrier.Tree.run] using good
  | ask i l r hl hr =>
    cases e : a i
    · have q := combine (a := a) (y := y) (z := z) (i := i) (d := d)
        (hl _) (hr _)
      rw [e] at q
      exact q
    have q := combine (a := a) (y := y) (z := z) (i := i) (d := d)
      (hr _) (hl _)
    rw [e] at q
    exact q

/-- One and the same procedure works on every preassigned response table. -/
theorem achieve {t : DT I} (pr : privateBits t) (ok : zeros t)
    (a : Input I) (d : ℕ) :
    ∃ p : DT I, fresh p ∧ footprint p ⊆ footprint t ∧
      ∀ y z, followsOne t a y z d → difficult t d a y (p.tested y) := by
  refine ⟨search a t d,search_fresh _ _ _ pr,search_space _ _ _,?_⟩
  intro y z q
  exact also_hard (wins t a y d pr ok (complete _ _ _ _ _ q))

end Hunt

end Direct.Anchor
