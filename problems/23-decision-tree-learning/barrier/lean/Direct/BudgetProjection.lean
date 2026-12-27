import Direct.BudgetTerminal

/-! Projection of an arbitrary fresh separating tree with an application to the search budget. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {F : Family I J} {law : (I → Bool) → Bool → Prop}

/-- The input tree need only be correct on prescribed labels. -/
theorem projection (raw : Tree (I × J)) (fr : raw.fresh)
    (a : ∀ i, Represented (F i)) (h : Separates F law raw) :
    Strategy F law raw.rank := by
  induction raw generalizing F with
  | leaf b =>
    exact ⟨.leaf b, trivial, trivial, le_rfl, fun z => h z⟩
  | ask p l r x y =>
    obtain ⟨i,j⟩ := p
    obtain ⟨xl,yr⟩ := children fr h
    rw [Tree.fresh] at fr
    have lo := x fr.1 (cut_rep F i j false a) xl
    have hi := y fr.2.1 (cut_rep F i j true a) yr
    rw [Tree.rank]
    have est := pin_join (a i) j
    have side := sides l.rank r.rank
    by_cases e : best (pin (F i) j false) = 0 ∧ best (pin (F i) j true) = 0
    · exact final_step a e.1 e.2 lo hi
    by_cases lt : 0 < best (pin (F i) j false) ∧ best (F i) ≤ best (pin (F i) j false)
    · exact lift_open a false lt.1 lo (d := 0) (by omega) (by omega)
    by_cases rt : 0 < best (pin (F i) j true) ∧ best (F i) ≤ best (pin (F i) j true)
    · exact lift_open a true rt.1 hi (d := 0) (by omega) (by omega)
    have du := steps _ _ _ est
    rcases side.2.2 with s|s
    · exact lift_open a false (by omega) lo (d := 1) (by omega) (by omega)
    · exact lift_open a true (by omega) hi (d := 1) (by omega) (by omega)

theorem affordable {raw : Tree (I × J)} (fr : raw.fresh)
    (a : ∀ i, Represented (F i)) (h : Separates F law raw)
    {w : I → ℕ} (floor : ∀ i, w i ≤ best (F i) - 1)
    {b : ℕ} (size : raw.volume ≤ 2^b) :
    ∃ t : Tree I, t.fresh ∧ t.depth w ≤ b - 1 ∧
      ∀ z, law (labels F z) (t.read (labels F z)) := by
  obtain ⟨t,ft,u,c,q⟩ := projection raw fr a h
  have d := (rank_volume raw).trans size
  have bd : raw.rank ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp d
  have le : t.depth w ≤ t.depth (price F) :=
    t.depth_mono (t.only_mono u fun i _ => floor i)
  exact ⟨t,ft,le.trans ((t.charged (price F)).trans (Nat.sub_le_sub_right (c.trans bd) 1)),q⟩

end Direct.Budget
