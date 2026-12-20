import Direct.FanAxis

/-! The modulus bound for every Boolean decision tree, even with repeated tests. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 2000000

variable {I : Type} [DecidableEq I] [Fintype I]

def digit (b : Bool) : ℂ := if b then 1 else 0

def realizes (P : Point I → ℂ) (t : UniformBarrier.Tree I) : Prop :=
  ∀ x, P (bits x) = digit (t.run x)

omit [Fintype I] in
theorem bits_update (x : Input I) (i : I) (b : Bool) :
    bits (Function.update x i b) = Function.update (bits x) i (digit b) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [bits,digit]
  simp [bits,Function.update_of_ne e]

/-- Each original bit may already have been overwritten by a constant. -/
def pinned (A : Input I → Input I) : Prop :=
  ∀ i, (∃ b, ∀ x, A x i = b) ∨ ∀ x, A x i = x i

omit [Fintype I] in
theorem more {A : Input I → Input I} (h : pinned A) (i : I) (b : Bool) :
    pinned (fun x => A (Function.update x i b)) := by
  intro j
  obtain ⟨c,hc⟩|free := h j
  · exact .inl ⟨c,fun x => hc _⟩
  by_cases e : j = i
  · subst j
    exact .inl ⟨b, fun x => (free _).trans (Function.update_self _ _ _)⟩
  exact .inr fun x => (free _).trans (Function.update_of_ne e _ _)

theorem norm_bound (t : UniformBarrier.Tree I) (P : Point I → ℂ)
    (h : flat P) (A : Input I → Input I) (ctx : pinned A)
    (rep : ∀ x, P (bits x) = digit (t.run (A x)))
    (z : Point I) (hz : ∀ i, safe (z i)) : ‖P z‖ ≤ t.leaves := by
  induction t generalizing P A with
  | leaf b =>
    have q : flat (fun _ : Point I => digit b) := by intro x i; dsimp; ring
    rw [extend_unique P _ h q rep]
    cases b <;> simp [digit,UniformBarrier.Tree.leaves]
  | ask i l r hl hr =>
    rw [UniformBarrier.Tree.leaves,Nat.cast_add]
    obtain ⟨b,same⟩|free := ctx i
    · cases b
      · have u := hl P h A ctx (fun x => by simpa [UniformBarrier.Tree.run,same] using rep x)
        exact le_add_of_le_of_nonneg u (by positivity)
      · have v := hr P h A ctx (fun x => by simpa [UniformBarrier.Tree.run,same] using rep x)
        exact le_add_of_nonneg_of_le (by positivity) v
    have child (b : Bool) (x : Input I) :
        P (Function.update (bits x) i (digit b)) =
          digit ((if b then r else l).run (A (Function.update x i b))) := by
      rw [← bits_update,rep]
      cases b <;> simp [UniformBarrier.Tree.run,free]
    have u := hl _ (flat_fixed h i 0) _ (more ctx i false) (child false)
    have v := hr _ (flat_fixed h i 1) _ (more ctx i true) (child true)
    rw [h z i]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (le_trans (mul_le_of_le_one_left (norm_nonneg _) (hz i).2) u)
      (le_trans (mul_le_of_le_one_left (norm_nonneg _) (hz i).1) v)

theorem norm_lift (t : UniformBarrier.Tree I) (P : Point I → ℂ)
    (h : flat P) (rep : realizes P t)
    (z : Point I) (hz : ∀ i, safe (z i)) : ‖P z‖ ≤ t.leaves :=
  norm_bound t P h id (fun _ => .inr (fun _ => rfl)) rep z hz

theorem diameter (t : UniformBarrier.Tree I) (P : Point I → ℂ)
    (h : flat P) (rep : realizes P t)
    {x y : Point I} (hx : ∀ i, safe (x i)) (hy : ∀ i, safe (y i)) :
    ‖P x - P y‖ ≤ 2 * (t.leaves : ℝ) := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_lift t P h rep x hx)
    (norm_lift t P h rep y hy))

end Direct.Fan
