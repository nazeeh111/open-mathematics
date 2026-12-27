import Direct.RelayExpense
import Direct.RelayTurn

/-! The last required request bounds all earlier required partners. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type} [DecidableEq I] {x : I → Bool}
  {t : Test I} {a i : I} {A : Finset I} {q V : ℕ}
  {w g : I → ℕ}

theorem final_touch (ne : A.Nonempty) (sub : A ⊆ t.seen x) :
    ∃ j ∈ A, A ⊆ through j t x := by
  induction t generalizing A with
  | stop v =>
    rw [Test.seen] at sub
    exact (ne.ne_empty (subset_empty.mp sub)).elim
  | ask k b u ih =>
    rw [Test.seen] at sub
    by_cases e : (A.erase k).Nonempty
    · have small : A.erase k ⊆ (u (x k)).seen x := by
        intro j h
        obtain ⟨a,b⟩ := mem_erase.mp h
        exact (mem_insert.mp (sub b)).resolve_left a
      obtain ⟨j,m,p⟩ := ih (x k) e small
      obtain ⟨a,b⟩ := mem_erase.mp m
      refine ⟨j,b,?_⟩
      rw [through,if_neg a.symm]
      intro z hz
      by_cases same : z = k
      · exact mem_insert.mpr (Or.inl same)
      exact mem_insert_of_mem (p (mem_erase.mpr ⟨same,hz⟩))
    have one : ∀ j ∈ A, j = k := by
      intro j m
      by_contra n
      exact e ⟨j,mem_erase.mpr ⟨n,m⟩⟩
    obtain ⟨j,m⟩ := ne
    have a := one j m
    refine ⟨k,a ▸ m,?_⟩
    rw [through,if_pos rfl]
    exact fun z h => mem_singleton.mpr (one z h)

theorem single_run {giant : I → I}
    (pos : ∀ k, 1 ≤ w k)
    (expensive : ∀ k ∈ A, V ≤ 2^(3*q)*w (giant k))
    (outside : ∀ k ∈ A, giant k ∉ A)
    (cap : ∀ z, (∏ i ∈ t.seen z, w i) ≤ V)
    (pivot : ∀ k ∈ A, ∃ y z, t.run x ≠ t.run y ∧ (∀ j, j ≠ k → x j = y j) ∧
      (∀ j, j ≠ giant k → y j = z j) ∧ t.run y ≠ t.run z) :
    (∏ k ∈ A, w k) ≤ 2^(3*q) := by
  by_cases e : A.Nonempty
  · have sub : A ⊆ t.seen x := by
      intro k m
      obtain ⟨y,_,p,d,_⟩ := pivot k m
      exact Test.forced p d
    obtain ⟨j,m,b⟩ := final_touch e sub
    obtain ⟨y,z,a,h,g,l⟩ := pivot j m
    exact arm_prefix pos (b.trans (receipt h)) (turn a h g l).2
      (outside j m) (expensive j m) (cap y)
  rw [not_nonempty_iff_eq_empty.mp e,prod_empty]
  exact Nat.one_le_pow _ _ (by decide)

end Direct.Relay
