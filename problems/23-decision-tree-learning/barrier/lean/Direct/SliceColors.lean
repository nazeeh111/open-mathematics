import Direct.SliceAvoid
import Direct.TollOuter

/-! A single coloring works for enough of its colors at once. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X I : Type} [DecidableEq X] [Fintype X]
    {H : I → Finset X} {J : Finset I} {d l : ℕ}

def outliers (J : Finset I) (H : I → Finset X) (l : ℕ) (c : Fin d) :=
  (J.filter fun i => d*l ≤ (H i).card).biUnion (fun i => misses c (H i))

theorem one_color (q : 4*J.card ≤ 2^l) (c : Fin d) :
    4*(outliers J H l c).card ≤ Fintype.card (X → Fin d) := by
  rcases J.eq_empty_or_nonempty with rfl|z
  · simp [outliers]
  let A := J.filter fun i => d*l ≤ (H i).card
  have a : A.card ≤ J.card := card_le_card (filter_subset _ _)
  let m := Fintype.card (X → Fin d)
  have h : J.card * (4*(outliers J H l c).card) ≤ J.card*m := by
    rw [← mul_assoc, mul_comm J.card]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_sum (g := fun _ => m) (fun i h =>
      rare_misses c _ q (mem_filter.mp h).2)).trans
      (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right m a)
  exact Nat.le_of_mul_le_mul_left h (card_pos.mpr z)

def badSet (J : Finset I) (H : I → Finset X) (l : ℕ) (r : X → Fin d) :=
  univ.filter fun c => r ∈ outliers J H l c

theorem average (q : 4*J.card ≤ 2^l) (p : 0 < d) :
    ∃ r : X → Fin d, 4*(badSet J H l r).card ≤ d := by
  classical
  have h : (∑ r : X → Fin d, 4*(badSet J H l r).card) ≤
      ∑ _r : X → Fin d, d := by
    have e : ∀ r : X → Fin d, 4*(badSet J H l r).card =
        ∑ c : Fin d, if r ∈ outliers J H l c then 4 else 0 := by
      intro r
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      rfl
    simp only [e]
    rw [sum_comm]
    have u : ∀ c : Fin d, (∑ r : X → Fin d,
        if r ∈ outliers J H l c then 4 else 0) ≤ Fintype.card (X → Fin d) := by
      intro c
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      have eq : (univ.filter fun r => r ∈ outliers J H l c) = outliers J H l c := by
        ext; simp
      rw [eq]
      exact one_color q c
    exact (sum_le_sum (s := univ) (fun i _ => u i)).trans_eq (by
      rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin,
        smul_eq_mul, smul_eq_mul, mul_comm])
  by_contra! n
  have u : (univ : Finset (X → Fin d)).Nonempty :=
    ⟨fun _ => ⟨0,p⟩,mem_univ _⟩
  exact (not_lt_of_ge h) (sum_lt_sum_of_nonempty u (fun r _ => n r))

theorem color_bound {r : X → Fin d} {j : Fin d}
    (h : j ∉ badSet J H l r) {i : I} (m : i ∈ J)
    (u : ∀ x ∈ H i, r x ≠ j) :
    (H i).card ≤ d*l := by
  by_contra! k
  exact h (mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
    ⟨i,mem_filter.mpr ⟨m,k.le⟩,mem_filter.mpr ⟨mem_univ _,u⟩⟩⟩)

end Direct.Slice
