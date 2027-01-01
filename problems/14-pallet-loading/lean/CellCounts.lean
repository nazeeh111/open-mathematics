import CellWeights

/-!
Compute the mixed residue table of whole tiles. A tile with side
lengths equal to the corresponding moduli contributes one to every
entry. The other orientation contributes a cyclic convolution of
the counts of starts. A small total number of starts implies a
zero in the table, even before proving distinctness of the slots.
-/
namespace PalletLoading.Cells.Section

open Finset

def starts (m n : ℕ) : List Origin → Board
  | [] => fun _ _ => 0
  | p::s => fun i j =>
    projected m p.1 i * projected n p.2 j + starts m n s i j

variable {m n W H u v : ℕ} {s : List Origin}

theorem score_tiles (fit : Fits W H u v s) (f g : ℕ → ℤ) :
    score W H f g (tiles u v s) =
      total s (fun p => intervalSum f p.1 u * intervalSum g p.2 v) := by
  induction s with
  | nil => simp [score,tiles]
  | cons t s ih =>
    have tail : Fits W H u v s := fun p hp => fit p (List.mem_cons_of_mem _ hp)
    have c := fit t List.mem_cons_self
    rw [tiles,score_add,total_cons,score_product c.1 c.2,ih tail]

theorem score_uniform (pm : 0 < m) (pn : 0 < n)
    (fit : Fits W H m n s) (i j : ℕ) :
    score W H (indicator m i) (indicator n j) (tiles m n s) = (s.length : ℤ) := by
  rw [score_tiles fit]
  have all (t : List Origin) : total t (fun _ => (1 : ℤ)) = t.length := by
    induction t with
    | nil => rfl
    | cons p l ih => rw [total_cons,ih,List.length_cons]; omega
  simp only [interval_full m i _ pm,interval_full n j _ pn,one_mul,all]

theorem mixed_add (m n x y : ℕ) (f g : Board) :
    mixed m n (fun i j => f i j + g i j) x y =
      mixed m n f x y + mixed m n g x y := by
  simp only [mixed,cycle,sum_add_distrib]

theorem mixed_single (m n x y : ℕ) (p : Origin) :
    mixed m n (fun i j => projected m p.1 i * projected n p.2 j) x y =
    intervalSum (lastResidue m n x) p.1 n * intervalSum (lastResidue n m y) p.2 m := by
  rw [interval_cycle,interval_cycle]
  unfold mixed cycle
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]

theorem score_mixed (fit : Fits W H n m s) (x y : ℕ) :
    score W H (lastResidue m n x) (lastResidue n m y) (tiles n m s) =
      mixed m n (starts m n s) x y := by
  induction s with
  | nil => simp [tiles,score,mixed,cycle,starts]
  | cons t s ih =>
    have tail : Fits W H n m s := fun p hp => fit p (List.mem_cons_of_mem _ hp)
    have c := fit t List.mem_cons_self
    rw [tiles,score_add,starts,mixed_add,mixed_single,score_product c.1 c.2,ih tail]

theorem entry_count (pm : 0 < m) (i : ℕ) :
    ∑ x ∈ range m, projected m i x = 1 := by
  rw [show projected m i = fun x => if i%m = x then (1 : ℤ) else 0 from rfl]
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt i pm))]

theorem starts_total (pm : 0 < m) (pn : 0 < n) (s : List Origin) :
    ∑ i ∈ range m, ∑ j ∈ range n, starts m n s i j = (s.length : ℤ) := by
  induction s with
  | nil => simp [starts]
  | cons p s ih =>
    simp only [starts,sum_add_distrib,←mul_sum,entry_count pm,entry_count pn,mul_one,
      ih,List.length_cons]
    omega

theorem starts_nonneg (m n : ℕ) (s : List Origin) (i j : ℕ) :
    0 ≤ starts m n s i j := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih =>
    rw [starts]
    apply add_nonneg _ ih
    unfold projected
    split_ifs <;> decide

theorem nonnegative_sum {f : ℕ → ℤ} (h : ∀ i < m, 0 ≤ f i) :
    0 ≤ ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    exact add_nonneg (ih fun i hi => h i (by omega)) (h n (by omega))

theorem starts_normal (pm : 0 < m) (pn : 0 < n) (small : s.length < m*n) :
    NormalTable m n (starts m n s) := by
  refine ⟨fun i _ j _ => starts_nonneg _ _ _ _ _,?_⟩
  by_contra none
  have entry (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :
      0 ≤ starts m n s i j - 1 := by
    have pos := starts_nonneg m n s i j
    have notZero : starts m n s i j ≠ 0 := fun h => none ⟨i,hi,j,hj,h⟩
    omega
  have sum : 0 ≤ ∑ i ∈ range m, ∑ j ∈ range n, (starts m n s i j - 1) :=
    nonnegative_sum (fun i hi => nonnegative_sum (entry i hi))
  simp only [sum_sub_distrib,starts_total pm pn,sum_const,card_range,nsmul_eq_mul,mul_one] at sum
  rw [←Int.ofNat_mul] at sum
  omega

theorem score_area (fit : Fits W H u v s) :
    score W H (fun _ => 1) (fun _ => 1) (tiles u v s) =
      ((s.length * (u*v) : ℕ) : ℤ) := by
  rw [score_tiles fit]
  clear fit
  induction s with
  | nil => simp
  | cons t s ih =>
    rw [total_cons,ih,List.length_cons,Nat.succ_mul]
    simp [intervalSum,Int.ofNat_mul,add_comm]

end PalletLoading.Cells.Section
