import HalfCuts

/-!
# Cut energies on a selection of rows

Match any even number of rows between two squares, using embeddings.
There is no group action on the squares. The sign vector is on the
common row index, so omitting one row at an odd order requires no
padding convention.
-/
namespace Balance.Restrict
open Frame Finset
variable {n d m : ℕ}

lemma selected_le {a b : ℕ} (e : Fin a ↪ Fin b) (f : Fin b → ℤ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (e i)) ≤ ∑ j, f j := by
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i

def signedCut (P : Layout n) (a : Fin d ↪ Fin n) (x : Vec d) (s k : Fin n) : ℤ :=
  ∑ i, left (coords P s) k (a i)*x i

def columnEnergy (P : Layout n) (a : Fin d ↪ Fin n) (x : Vec d) (s : Fin n) : ℤ :=
  ∑ k, 2 * (signedCut P a x s k)^2

def energy (P : Layout n) (a : Fin d ↪ Fin n) (x : Vec d) : ℤ :=
  ∑ s, columnEnergy P a x s

lemma column_nonneg (P : Layout n) (a : Fin d ↪ Fin n) (x : Vec d) (s : Fin n) :
    0 ≤ columnEnergy P a x s :=
  sum_nonneg fun _ _ => mul_nonneg (by decide) (sq_nonneg _)

private lemma one_cut (x y : Vec d) (hx : ∑ i, x i = 0) :
    (∑ i, ∑ j, -(y i+y j-2*(y i*y j))*x i*x j) =
      2 * (∑ i, y i*x i)^2 := by
  have e (i j : Fin d) :
      -(y i+y j-2*(y i*y j))*x i*x j =
        2*((y i*x i)*(y j*x j)) - y i*x i*x j - x i*(y j*x j) := by ring
  simp_rw [e]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, hx]
  ring

lemma energy_eq (P : Layout n) (a : Fin d ↪ Fin n) (x : Vec d)
    (hx : ∑ i, x i = 0) :
    energy P a x = ∑ i, ∑ j, -(P.D (a i) (a j))*x i*x j := by
  have one (s : Fin n) :
      (∑ i, ∑ j, -sep (coords P s) (a i) (a j)*x i*x j) =
        columnEnergy P a x s := by
    simp_rw [cut_sep]
    simp only [← sum_neg_distrib, sum_mul]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun k _ =>
      one_cut x (fun i => left (coords P s) k (a i)) hx
  unfold energy
  simp_rw [← one]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Layout.D, ← sum_neg_distrib, sum_mul]
  rfl

/-- A comparison with the uniform off-diagonal distance.
Both signs are needed when comparing two different squares. -/
theorem bracket (P : Layout n) (a : Fin d ↪ Fin n) (x : Vec d)
    (hx : ∑ i, x i = 0) (hs : ∀ i, x i = 1 ∨ x i = -1) :
    (n:ℤ)*(n+1)*d - 2*P.triple ≤ 3*energy P a x ∧
    3*energy P a x ≤ (n:ℤ)*(n+1)*d + 2*P.triple := by
  let cost (i j : Fin n) := if j = i then (0:ℤ) else |P.centered i j|
  have nn (i j : Fin n) : 0 ≤ cost i j := by
    unfold cost
    split
    · exact le_refl _
    · exact abs_nonneg _
  have cap : (∑ i, ∑ j, cost (a i) (a j)) ≤ 2*P.triple := by
    rw [← P.off_abs]
    exact (sum_le_sum (s := univ) fun i _ =>
      selected_le a (cost (a i)) (nn _)).trans
        (selected_le a (fun i => ∑ j, cost i j)
          fun i => sum_nonneg fun j _ => nn i j)
  let R (i j : Fin d) := 3 * (-(P.D (a i) (a j))*x i*x j) +
        (n:ℤ)*(n+1)*x i*x j - (if j=i then (n:ℤ)*(n+1) else 0)
  have est (i j : Fin d) : |R i j| ≤ cost (a i) (a j) := by
    by_cases e : j = i
    · subst j
      rcases hs i with h|h <;> simp [R,cost,h]
    · have ne : a j ≠ a i := fun h => e (a.injective h)
      simp only [R, cost, Layout.centered, if_neg e, if_neg ne]
      rcases hs i with hi|hi <;> rcases hs j with hj|hj <;>
        rw [hi,hj] <;> simp only [abs_eq_max_neg] <;> apply max_le <;>
        first | (apply le_trans _ (le_max_left _ _); linarith) |
          (apply le_trans _ (le_max_right _ _); linarith)
  have total : (∑ i, ∑ j, R i j) =
      3*energy P a x - (n:ℤ)*(n+1)*d := by
    rw [energy_eq P a x hx]
    simp only [R, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
      ← mul_sum, hx, mul_zero, sum_const_zero, add_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hi := (sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => (le_abs_self _).trans (est i j)).trans cap
  have lo := (sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => (neg_le_abs _).trans (est i j)).trans cap
  simp only [sum_neg_distrib, total] at lo hi
  omega

/-- If the selected rows are ordered in one column, that column
alone has at least the aligned energy of an entire smaller grid. -/
theorem aligned (P : Layout n) (a : Fin d ↪ Fin n) (w : Fin n)
    (h : StrictMono fun i => P.pos (a i) w) (hd : d = 2*m) :
    (d:ℤ)*((d:ℤ)^2+2) ≤ 6*columnEnergy P a (half m id) w := by
  let e : Fin d ↪ Fin n := ⟨fun i => P.pos (a i) w,h.injective⟩
  have eq : (d:ℤ)*((d:ℤ)^2+2) = 6 * ∑ j, 2*(signedCut P a (half m id) w (e j))^2 := by
    rw [← aligned_energy Function.bijective_id hd, cuts _ _ (center_half Function.bijective_id hd)]
    have same (i j : Fin d) : left (coords P w) (e j) (a i) = left id j i := by
      change (if P.pos (a j) w < P.pos (a i) w then (1 : ℤ) else 0) =
          (if j < i then (1:ℤ) else 0)
      have eij : P.pos (a j) w < P.pos (a i) w ↔ j < i := h.lt_iff_lt
      simp only [eij]
    simp only [signedCut, same]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (selected_le e
    (fun k => 2*(signedCut P a (half m id) w k)^2)
      fun _ => mul_nonneg (by decide) (sq_nonneg _)) (by decide)

end Balance.Restrict
