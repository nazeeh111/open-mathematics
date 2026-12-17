import Direct.DepthGroups

/-! Maximum one-label weight. The proof only requires that some input
has the opposite label. Thus it also applies to a constant opposite branch. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

variable {I J : Type} [DecidableEq I] [Fintype I] {d : ℕ}
  {A : Finset J} {P : J → Finset I} {x : J → Input I}
  {i : I} {f : Fn I} {b c : Bool} {w : Bool → ℝ} {M : ℝ}

def best (w : Bool → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (best w n+w true) ((best w n)^2 + (w true+w false)*best w n)

theorem best_nonneg (pos : ∀ b, 0 ≤ w b) (n : ℕ) : 0 ≤ best w n := by
  induction n with
  | zero => exact le_rfl
  | succ t ih => rw [best]; exact (add_nonneg ih (pos _)).trans (le_max_left _ _)

theorem top_bit (cmp : w false ≤ w true) (c : Bool) : w c ≤ w true := by
  cases c
  · exact cmp
  exact le_rfl

theorem max_cost (pos : ∀ b, 0 ≤ w b) (cmp : w false ≤ w true) (c : Bool) :
    M*w (!c) + max 1 (w c+M)*M ≤ max (M+w true) (M^2+(w true+w false)*M) := by
  rcases le_total 1 (w c+M) with h|h
  · rw [max_eq_right h]
    apply le_trans _ (le_max_right _ _)
    cases c <;> simp only [Bool.not_true,Bool.not_false] <;> exact le_of_eq (by ring)
  rw [max_eq_left h]
  apply le_trans _ (le_max_left _ _)
  have e : M ≤ 1 := by linarith only [pos c,h]
  linarith only [mul_le_mul_of_nonneg_right e (pos (!c)),top_bit cmp (!c)]

theorem split_bound (pos : ∀ b, 0 ≤ w b) (cmp : w false ≤ w true) (ih : BoundAt I d w M)
    (sub : ∀ u, Realized d (step f i u)) (first : Avoid (step f i c) b) :
    Below w f b (max (M+w true) (M^2+(w true+w false)*M)) := by
  intro J A P x v
  let r := fun j => i ∈ P j ∧ x j i = !c
  let a := portion A r
  let u := portion A (fun j => ¬r j)
  have fixed : ∀ j ∈ a, i ∈ P j ∧ x j i = !c := fun _ h => (in_portion.mp h).2
  have compat : ∀ j ∈ u, i ∈ P j → x j i = c := by
    intro j hj mem
    by_contra ne
    exact (in_portion.mp hj).2 ⟨mem,(show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ ne⟩
  have va : Signed a P x f b := v.sub (portion_sub _ _)
  have vu : Signed u P x f b := v.sub (portion_sub _ _)
  rw [mass_split w A P x r]
  by_cases other : Avoid (step f i (!c)) b
  · have extra := partial_cover pos vu compat ih sub first
      (le_max_left 1 (w c+M)) (fun _ => le_max_right _ _)
    have term := root_mass pos va fixed (ih (sub _) other)
    exact (add_le_add term extra).trans (max_cost pos cmp c)
  have extra := partial_cover pos vu compat ih sub first (le_refl 1)
    (fun h => (other h).elim)
  have term := root_mass pos va fixed (mono_bound w other)
  rw [one_mul] at extra term
  exact (add_le_add (term.trans (top_bit cmp _)) extra).trans
    ((add_comm _ _).le.trans (le_max_left _ _))

theorem upper (I : Type) [Fintype I] [DecidableEq I] (w : Bool → ℝ) (pos : ∀ b, 0 ≤ w b) (cmp : w false ≤ w true) (d : ℕ) :
    BoundAt I d w (best w d) := by
  induction d with
  | zero =>
    rintro f b ⟨t,bound,rfl⟩ ⟨y,ne⟩ J A P x v
    cases t with
    | leaf val =>
      have empty : A = ∅ := eq_empty_iff_forall_not_mem.mpr fun j h => ne (v.2 j h).2
      simp [mass,empty,best]
    | ask => rw [height] at bound;omega
  | succ d ih =>
    rintro f b ⟨t,bound,rfl⟩ ⟨y,ne⟩
    cases t with
    | leaf val =>
      intro J A P x v
      have empty : A = ∅ := eq_empty_iff_forall_not_mem.mpr fun j h => ne (v.2 j h).2
      rw [empty,mass,sum_empty]
      exact best_nonneg pos _
    | ask i L R =>
      rw [best]
      apply split_bound (i := i) (c := y i) pos cmp ih (descend bound)
      exact ⟨y,by rw [step_same rfl];exact ne⟩

theorem one_label (pos : ∀ b, 0 ≤ w b) (cmp : w false ≤ w true) (t : UniformBarrier.Tree I)
    (h : height t ≤ d) (diff : Avoid t.run b)
    (v : Signed A P x t.run b) :
    mass w A P x ≤ best w d :=
  upper I w pos cmp d ⟨t,h,rfl⟩ diff v

end Direct.Primes.Depth
