import Direct.FitDisc
import Direct.SectionMaskSample

/-!
# Subcube discrepancy for tests of finitely many tree readings

Replacing each input coordinate by a constant or a copied bit preserves
a leaf bound. Reading several such trees sequentially multiplies their
leaf bounds. Any event determined by these readings is therefore estimated
on a regular sample to within its subcube discrepancy times that product.
-/

open Finset UniformBarrier
open Direct.Repetition.Prune (avg disagree dist)
open Direct.Repetition.Sample (mean)
open Direct.Fit (Regular empirical)
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

variable {V I A X Ω Z : Type} {s : ℕ}

/-- A Boolean reading has a decision tree of at most `s` leaves. -/
def Readable (s : ℕ) (f : Input V → Bool) : Prop :=
  ∃ t : UniformBarrier.Tree V, t.leaves ≤ s ∧ ∀ x, t.run x = f x

/-- Each coordinate is fixed in advance or copies one coordinate of the seed. -/
def Wiring (p : Input V → Input I) : Prop :=
  ∀ i, (∃ b, ∀ x, p x i = b) ∨ ∃ j, ∀ x, p x i = x j

private theorem wire_tree {p : Input V → Input I} (wire : Wiring p)
    (t : UniformBarrier.Tree I) : Readable t.leaves (fun x => t.run (p x)) := by
  induction t with
  | leaf b => exact ⟨.leaf b, le_rfl, fun _ => rfl⟩
  | ask i l r hl hr =>
    obtain ⟨u, cu, eu⟩ := hl
    obtain ⟨v, cv, ev⟩ := hr
    rcases wire i with ⟨b, hb⟩ | ⟨j, hj⟩
    · cases b with
      | false =>
          exact ⟨u, cu.trans (Nat.le_add_right _ _), fun x => by simp [Tree.run, hb, eu]⟩
      | true =>
          exact ⟨v, cv.trans (Nat.le_add_left _ _), fun x => by simp [Tree.run, hb, ev]⟩
    · exact ⟨.ask j u v, Nat.add_le_add cu cv, fun x => by simp [Tree.run, hj, eu, ev]⟩

theorem Readable.wire {p : Input V → Input I} {f : Input I → Bool}
    (h : Readable s f) (wire : Wiring p) : Readable s (fun x => f (p x)) := by
  obtain ⟨t, cap, eq⟩ := h
  obtain ⟨u, bound, same⟩ := wire_tree wire t
  exact ⟨u, bound.trans cap, fun x => (same x).trans (eq _)⟩

private def follow (u : Bool → UniformBarrier.Tree V) :
    UniformBarrier.Tree V → UniformBarrier.Tree V
  | .leaf b => u b
  | .ask i l r => .ask i (follow u l) (follow u r)

private theorem run_follow (u : Bool → UniformBarrier.Tree V) (t : UniformBarrier.Tree V)
    (x : Input V) : (follow u t).run x = (u (t.run x)).run x := by
  induction t with
  | leaf b => rfl
  | ask i l r hl hr => cases h : x i <;> simp [follow, Tree.run, h, hl, hr]

private theorem leaves_follow {u : Bool → UniformBarrier.Tree V} (t : UniformBarrier.Tree V)
    (cap : ∀ b, (u b).leaves ≤ s) : (follow u t).leaves ≤ t.leaves * s := by
  induction t with
  | leaf b => simpa only [follow, Tree.leaves, one_mul] using cap b
  | ask i l r hl hr =>
    rw [follow, Tree.leaves, Tree.leaves, Nat.add_mul]
    exact Nat.add_le_add hl hr

/-- The decoder can be an arbitrary function of the answers. It is enough
that agreement on the readings determines membership. -/
theorem tree_of_reads [Fintype A] {E : Input V → Prop} {read : A → Input V → Bool}
    (small : ∀ a, Readable s (read a))
    (determines : ∀ x y, (∀ a, read a x = read a y) → (E x ↔ E y)) :
    ∃ t : UniformBarrier.Tree V, t.leaves ≤ s ^ Fintype.card A ∧
      ∀ x, t.run x = true ↔ E x := by
  suffices aux : ∀ S : Finset A, ∀ Q : Input V → Prop,
      (∀ x y, Q x → Q y → (∀ a ∈ S, read a x = read a y) → (E x ↔ E y)) →
      ∃ t : UniformBarrier.Tree V, t.leaves ≤ s ^ S.card ∧ ∀ x, Q x → (t.run x = true ↔ E x) by
    obtain ⟨t, cap, same⟩ := aux univ (fun _ => True)
      (fun x y _ _ eq => determines x y fun a => eq a (mem_univ _))
    exact ⟨t, by simpa using cap, fun x => same x trivial⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Q same
    by_cases yes : ∃ x, Q x ∧ E x
    · obtain ⟨x, hx, hit⟩ := yes
      refine ⟨.leaf true, by simp [Tree.leaves], fun y hy => ?_⟩
      exact iff_of_true rfl ((same x y hx hy (by simp)).mp hit)
    · refine ⟨.leaf false, by simp [Tree.leaves], fun y hy => ?_⟩
      exact iff_of_false Bool.false_ne_true (fun hit => yes ⟨y, hy, hit⟩)
  | @insert a S ha ih =>
    intro Q same
    have branch (b : Bool) : ∃ t : UniformBarrier.Tree V, t.leaves ≤ s ^ S.card ∧
        ∀ x, (Q x ∧ read a x = b) → (t.run x = true ↔ E x) := by
      apply ih
      rintro x y ⟨hx, ax⟩ ⟨hy, ay⟩ agree
      apply same x y hx hy
      intro i hi
      rcases mem_insert.mp hi with rfl | mem
      · exact ax.trans ay.symm
      · exact agree i mem
    choose u cap success using branch
    obtain ⟨t, limit, eval⟩ := small a
    refine ⟨follow u t, ?_, fun x hx => ?_⟩
    · rw [card_insert_of_not_mem ha, pow_succ']
      exact (leaves_follow t cap).trans (Nat.mul_le_mul_right _ limit)
    · rw [run_follow, eval]
      exact success _ x ⟨hx, rfl⟩

variable [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Z] [Nonempty Z]

/-- Discarding a fixed-size unused word leaves the uniform marginal. -/
private theorem avg_project (e : Input V ≃ Ω × Z) (g : Ω → ℚ) :
    avg (fun x => g (e x).1) = mean g := by
  have sum := e.sum_comp (fun yz => g yz.1)
  rw [Fintype.sum_prod_type] at sum
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum] at sum
  rw [avg, mean, sum, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm]
  exact mul_div_mul_right _ _ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℚ) < Fintype.card Z).ne'

variable [Fintype X] [Nonempty Ω]

theorem accurate_of_reads [Fintype A] {W : X → Input V} {δ : ℚ}
    {n : ℕ} (pos : 0 < n) (reg : Regular W δ)
    (e : Input V ≃ Ω × Z) (E : Finset Ω) (read : A → Input V → Bool)
    (small : ∀ a, Readable s (read a))
    (determines : ∀ x y, (∀ a, read a x = read a y) → ((e x).1 ∈ E ↔ (e y).1 ∈ E))
    (disc : (s : ℚ) ^ Fintype.card A * δ ≤ 1 / (2 * (n : ℚ))) :
    Accurate n (fun j => (e (W j)).1) E := by
  letI : Nonempty X := reg.nonempty
  obtain ⟨t, cap, hit⟩ := tree_of_reads (E := fun x => (e x).1 ∈ E) small determines
  have point : (fun x => disagree (t.run x) ((Tree.leaf false).run x)) =
      fun x => indicator E (e x).1 := by
    funext x
    cases hx : t.run x <;> simp [disagree, Tree.run, indicator, ← hit x, hx]
  have near := reg.disagree_le t (.leaf false)
  rw [dist, point, avg_project e (indicator E), Tree.leaves, Nat.cast_one, mul_one] at near
  have limit : (t.leaves : ℚ) ≤ (s : ℚ) ^ Fintype.card A := by exact_mod_cast cap
  apply accurate_of_mean pos
  exact near.trans ((mul_le_mul_of_nonneg_right limit reg.nonneg).trans disc)

end Direct.Section.Mask
