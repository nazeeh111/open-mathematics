import Cyclic

/-! A separable estimate for a weighted distance sum after rank changes of at
most one. The estimate permits negative weights. Potentials on the ranks
cancel because the new and old ranks are permutations. -/

namespace Balance.Adjacent
open Finset
variable {n : ℕ}

def Close (f g : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, |((g i).val : ℤ) - (f i).val| ≤ 1

/-- At a cut between two consecutive old ranks, the only possible
up-crossing and down-crossing have equal indicator functions. -/
lemma crossing {f g : Equiv.Perm (Fin n)} (h : Close f g) {i j : Fin n}
    (hij : (f j).val = (f i).val + 1) :
    (g i = f j ↔ g j = f i) := by
  let v (a : Fin n) : ℤ := if a.val ≤ (f i).val then 1 else 0
  have eq : ∑ k, (v (f k) - v (g k)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp f v, Equiv.sum_comp g v, sub_self]
  have term (k : Fin n) :
      v (f k) - v (g k) =
        (if k = i then (if g i = f j then 1 else 0 : ℤ) else 0) -
        (if k = j then (if g j = f i then 1 else 0 : ℤ) else 0) := by
    have hk := h k
    rw [abs_eq_max_neg] at hk
    have hne : i ≠ j := by intro e; subst j; omega
    dsimp only [v]
    by_cases hi : k = i
    · subst k
      simp only [if_pos rfl, if_neg hne, Fin.ext_iff]
      split_ifs <;> omega
    by_cases hj : k = j
    · subst k
      simp only [if_pos rfl, if_neg hi, Fin.ext_iff]
      split_ifs <;> omega
    have ni : (f k).val ≠ (f i).val := fun e => hi (f.injective (Fin.ext e))
    have nj : (f k).val ≠ (f j).val := fun e => hj (f.injective (Fin.ext e))
    rw [if_neg hi, if_neg hj]
    split_ifs <;> omega
  simp_rw [term] at eq
  rw [sum_sub_distrib] at eq
  simp only [sum_ite_eq', mem_univ, if_true] at eq
  split_ifs at eq <;> simp_all

/-- Twice the contribution allocated to one endpoint. -/
def part (a b u : ℕ) : ℤ :=
  if a = b then 0 else if u = b then |(a : ℤ)-b|
    else 2 * |(u : ℤ)-b| - |(a : ℤ)-b|

private lemma ordered {f g : Equiv.Perm (Fin n)} (h : Close f g) {i j : Fin n}
    (hij : (f i).val < (f j).val) :
    part (f i).val (f j).val (g i).val + part (f j).val (f i).val (g j).val =
      2 * |((g i).val : ℤ) - (g j).val| := by
  have hi := h i
  have hj := h j
  rw [abs_eq_max_neg] at hi hj
  have cr : (g i).val = (f j).val ↔ (g j).val = (f i).val := by
    by_cases e : (f j).val = (f i).val + 1
    · simpa only [Fin.ext_iff] using crossing h e
    omega
  unfold part
  rw [if_neg hij.ne, if_neg hij.ne']
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

lemma share {f g : Equiv.Perm (Fin n)} (h : Close f g) (i j : Fin n) :
    part (f i).val (f j).val (g i).val + part (f j).val (f i).val (g j).val =
      2 * |((g i).val : ℤ) - (g j).val| := by
  rcases lt_trichotomy (f i).val (f j).val with hl|he|hr
  · exact ordered h hl
  · obtain rfl := f.injective (Fin.ext he)
    simp [part]
  · rw [add_comm, abs_sub_comm]
    exact ordered h hr

def peak (n a : ℕ) (v : ℕ → ℤ) :=
  max (max (v (a-1)) (v a)) (if a+1 < n then v (a+1) else v a)

lemma peak_le {a b : Fin n} (h : |((b.val : ℤ) - a.val)| ≤ 1) (v : ℕ → ℤ) :
    v b.val ≤ peak n a.val v := by
  rw [abs_eq_max_neg] at h
  rcases show b.val = a.val-1 ∨ b.val = a.val ∨
      (b.val = a.val+1 ∧ a.val+1 < n) by omega with e|e|⟨e,e'⟩
  · rw [e, peak]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  · rw [e, peak]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [e, peak, if_pos e']
    exact le_max_right _ _

def score (Z : Fin n → Fin n → ℤ) (y : Fin n → ℕ) : ℤ :=
  ∑ i, ∑ j, Z i j * |(y i : ℤ) - y j|

def cap (Z : Fin n → Fin n → ℤ) (x : Fin n → ℕ) (p : ℕ → ℤ) :=
  ∑ i, peak n (x i) (fun u => (∑ j, Z i j * part (x i) (x j) u) + p (x i) - p u)

theorem price {f g : Equiv.Perm (Fin n)} (h : Close f g)
    {Z : Fin n → Fin n → ℤ} (hs : ∀ i j, Z i j = Z j i) (p : ℕ → ℤ) :
    score Z (fun i => (g i).val) ≤ cap Z (fun i => (f i).val) p := by
  let A (i j : Fin n) := Z i j * part (f i).val (f j).val (g i).val
  have alloc : score Z (fun i => (g i).val) = ∑ i, ∑ j, A i j := by
    have aux : 2 * score Z (fun i => (g i).val) = ∑ i, ∑ j, (A i j + A j i) := by
      unfold score
      simp_rw [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      dsimp [A]
      rw [← hs i j, ← mul_add, share h i j]
      ring
    simp_rw [sum_add_distrib] at aux
    rw [sum_comm (f := fun i j => A j i)] at aux
    omega
  have hp : ∑ i, p (f i).val = ∑ i, p (g i).val :=
    (Equiv.sum_comp f (fun x => p x.val)).trans (Equiv.sum_comp g (fun x => p x.val)).symm
  rw [alloc]
  calc
    _ = ∑ i, ((∑ j, A i j) + p (f i).val - p (g i).val) := by
      rw [sum_sub_distrib, sum_add_distrib, hp, add_sub_cancel_right]
    _ ≤ _ := sum_le_sum fun i _ =>
      peak_le (h i) (fun u => (∑ j, Z i j * part (f i).val (f j).val u) +
        p (f i).val - p u)

end Balance.Adjacent
