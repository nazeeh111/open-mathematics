import Balance

/-! Integer potentials on the lattice of partial rank assignments. -/

namespace Balance.Blocks

abbrev Grid := ℕ → ℕ → ℤ
abbrev Vertices := List (ℕ × ℕ)

/-- The endpoint is at the head of the list. The origin is omitted. -/
inductive Path : ℕ → ℕ → Vertices → Prop where
  | nil : Path 0 0 []
  | right {i j l} : Path i j l → Path (i+1) j ((i+1,j) :: l)
  | up {i j l} : Path i j l → Path i (j+1) ((i,j+1) :: l)

def total (C : Grid) (l : Vertices) := (l.map (fun v => C v.1 v.2)).sum

/-- A lower bound certificate for all paths in the grid up to the endpoint. -/
structure Potential (M N : ℕ) (C V : Grid) : Prop where
  start : V 0 0 = 0
  right : ∀ i j, i < M → j ≤ N → V (i+1) j ≤ V i j + C (i+1) j
  up : ∀ i j, i ≤ M → j < N → V i (j+1) ≤ V i j + C i (j+1)

theorem path_bound {M N i j : ℕ} {C V : Grid} (p : Potential M N C V)
    {l : Vertices} (h : Path i j l) (hi : i ≤ M) (hj : j ≤ N) :
    V i j ≤ total C l := by
  induction h with
  | nil => simp [p.start, total]
  | @right i j l _ ih =>
    have he : total C ((i+1,j) :: l) = C (i+1) j + total C l := by simp [total]
    rw [he, add_comm _ (total C l)]
    exact (p.right i j hi hj).trans (add_le_add_right (ih (by omega) hj) _)
  | @up i j l _ ih =>
    have he : total C ((i,j+1) :: l) = C i (j+1) + total C l := by simp [total]
    rw [he, add_comm _ (total C l)]
    exact (p.up i j hi hj).trans (add_le_add_right (ih hi (by omega)) _)

theorem of_recurrence {M N : ℕ} {C V : Grid}
    (start : V 0 0 = 0)
    (axis : ∀ i, i < M → V (i+1) 0 = V i 0 + C (i+1) 0)
    (other : ∀ j, j < N → V 0 (j+1) = V 0 j + C 0 (j+1))
    (cell : ∀ i j, i < M → j < N →
      V (i+1) (j+1) = min (V i (j+1)) (V (i+1) j) + C (i+1) (j+1)) :
    Potential M N C V := by
  refine ⟨start, ?_, ?_⟩
  · intro i j hi hj
    cases j with
    | zero => exact (axis _ hi).le
    | succ k =>
      rw [cell i k hi hj]
      exact add_le_add_right (min_le_left _ _) _
  · intro i j hi hj
    cases i with
    | zero => exact (other _ hj).le
    | succ k =>
      rw [cell k j hi hj]
      exact add_le_add_right (min_le_right _ _) _

theorem price_bound {M N : ℕ} {l : Vertices} (h : Path M N l)
    (C W V : Grid) (r q lo hi : ℤ)
    (p : Potential M N (fun i j => r * C i j + q * W i j) V)
    (lower : lo ≤ total W l) (upper : total W l ≤ hi) :
    V M N - max (q * lo) (q * hi) ≤ r * total C l := by
  have hb := path_bound p h le_rfl le_rfl
  have split (s : Vertices) :
      total (fun i j => r * C i j + q * W i j) s = r * total C s + q * total W s := by
    induction s with
    | nil => simp [total]
    | cons a t ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring
  rw [split] at hb
  have he : q * total W l ≤ max (q * lo) (q * hi) := by
    rcases le_total q 0 with hq | hq
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left lower hq)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left upper hq)
  omega

open Finset
theorem weighted {n : ℕ} (C : Fin n → Grid) (w : Fin n → ℤ) (l : Vertices) :
    total (fun i j => ∑ s, w s * C s i j) l = ∑ s, w s * total (C s) l := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp_rw [mul_add, sum_add_distrib]

end Balance.Blocks
