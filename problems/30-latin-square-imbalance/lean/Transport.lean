import Growth

/-! # From rank movements to changes of cuts

All costs use ordinary distances. The source and destination ranks
must each be distinct but need not cover the target grid.
-/
namespace Balance.Growth
open Frame Finset Restrict
variable {n N d : ℕ}

private lemma packing (T : Finset (Fin d)) (v : Fin d → ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, v i = v j → i = j) :
    (T.card : ℤ)^2 ≤ ∑ i ∈ T, (2*(v i:ℤ)+1) := by
  let e (i j : Fin d) : ℤ := if v j < v i then 1 else 0
  have row (i : Fin d) : (∑ j ∈ T, e i j) ≤ (v i:ℤ) := by
    have a : #{j ∈ T | v j < v i} ≤ #(range (v i)) := by
      apply card_le_card_of_injOn v
      · intro j hj
        exact mem_range.mpr (mem_filter.mp hj).2
      · intro j hj k hk w
        exact h j (mem_filter.mp hj).1 k (mem_filter.mp hk).1 w
    rw [card_range] at a
    simpa only [e, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using
      (show ((#{j ∈ T | v j < v i} : ℕ) : ℤ) ≤ v i by exact_mod_cast a)
  have eij (i : Fin d) (hi : i ∈ T) (j : Fin d) (hj : j ∈ T) :
      e i j + e j i + (if j = i then 1 else 0) = 1 := by
    by_cases eq : j = i
    · subst j; simp [e]
    · have hh : v i ≠ v j := fun w => eq (h i hi j hj w).symm
      simp only [e, if_neg eq]
      split_ifs <;> omega
  have sym : (∑ i ∈ T, ∑ j ∈ T, e j i) = ∑ i ∈ T, ∑ j ∈ T, e i j := sum_comm
  have eq : (∑ i ∈ T, ∑ j ∈ T, (e i j + e j i + (if j=i then 1 else 0))) =
      (T.card:ℤ)^2 := by
    calc
      _ = ∑ _i ∈ T, ∑ _j ∈ T, (1:ℤ) :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => eij i hi j hj
      _ = _ := by simp [sq]
  have diag : (∑ i ∈ T, ∑ j ∈ T, if j=i then (1:ℤ) else 0) = T.card := by
    calc
      _ = ∑ _i ∈ T, (1:ℤ) := sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  simp only [sum_add_distrib, sym, diag] at eq
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  linarith [sum_le_sum (s := T) fun i _ => row i]

private def cross (f g : Fin d → Fin N) (k : Fin N) :=
  univ.filter (fun i => f i ≤ k ∧ k < g i)

private def travel (f g : Fin d → Fin N) (i : Fin d) :=
  |((f i).val:ℤ) - (g i).val|

private lemma one_way (f g : Fin d → Fin N) (hf : Function.Injective f)
    (hg : Function.Injective g) (k : Fin N) :
    (↑(cross f g k).card : ℤ)^2 ≤ ∑ i ∈ cross f g k, travel f g i := by
  let T := cross f g k
  let u (i : Fin d) := k.val-(f i).val
  let v (i : Fin d) := (g i).val-(k.val+1)
  have data (i : Fin d) (hi : i ∈ T) : (f i).val ≤ k.val ∧ k.val < (g i).val :=
    (mem_filter.mp hi).2
  have a := packing T u (by
    intro i hi j hj w
    apply hf; apply Fin.ext
    unfold u at w
    have := data i hi; have := data j hj
    omega)
  have b := packing T v (by
    intro i hi j hj w
    apply hg; apply Fin.ext
    unfold v at w
    have := data i hi; have := data j hj
    omega)
  have eq : (∑ i ∈ T, (2*(u i:ℤ)+1)) + (∑ i ∈ T, (2*(v i:ℤ)+1)) =
      2 * ∑ i ∈ T, travel f g i := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := data i hi
    unfold u v travel
    rw [abs_eq_max_neg]
    omega
  change (T.card:ℤ)^2 ≤ ∑ i ∈ T, travel f g i
  linarith

private def hit (f g : Fin d → Fin N) (i : Fin d) (k : Fin N) : ℤ :=
  |left id k (f i)-left id k (g i)|

private lemma single (f g : Fin d → Fin N) (hf : Function.Injective f)
    (hg : Function.Injective g) (k : Fin N) :
    (∑ i, hit f g i k)^2 ≤ 2 * ∑ i, hit f g i k * travel f g i := by
  have e (i : Fin d) : hit f g i k =
      (if f i ≤ k ∧ k < g i then 1 else 0) +
      (if g i ≤ k ∧ k < f i then 1 else 0) := by
    simp only [hit, left, id_eq, abs_eq_max_neg]
    split_ifs <;> omega
  have ef (i : Fin d) : hit f g i k * travel f g i =
      (if f i ≤ k ∧ k < g i then travel f g i else 0) +
      (if g i ≤ k ∧ k < f i then travel g f i else 0) := by
    have h : travel g f i = travel f g i := abs_sub_comm _ _
    rw [e,h]; split_ifs <;> ring
  have he : (∑ i, hit f g i k) =
      ((cross f g k).card:ℤ) + (cross g f k).card := by
    simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, cross]
  have ht : (∑ i, hit f g i k * travel f g i) =
      (∑ i ∈ cross f g k, travel f g i) + ∑ i ∈ cross g f k, travel g f i := by
    simp only [ef, sum_add_distrib, ← sum_filter, cross]
  rw [he,ht]
  nlinarith [one_way f g hf hg k, one_way g f hg hf k,
    sq_nonneg (((cross f g k).card:ℤ)-(cross g f k).card)]

theorem transport (f g : Fin d → Fin N) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    (∑ k, (∑ i, |left id k (f i)-left id k (g i)|)^2) ≤
    2 * ∑ i, ((f i).val - ((g i).val:ℤ))^2 := by
  have e (i : Fin d) : (∑ k, hit f g i k) = travel f g i := by
    change _ = sep id (f i) (g i)
    rw [cut_sep]
    refine sum_congr rfl fun k _ => ?_
    unfold hit left
    split_ifs <;> decide
  have a := sum_le_sum (s := univ) fun k _ => single f g hf hg k
  rw [← mul_sum, sum_comm (f := fun k i => hit f g i k * travel f g i)] at a
  have exact_one (i : Fin d) : (∑ k, hit f g i k * travel f g i) =
      ((f i).val - ((g i).val:ℤ))^2 := by
    rw [← sum_mul, e]
    unfold travel
    rw [abs_eq_max_neg]
    rcases le_total ((f i).val - ((g i).val:ℤ)) (-((f i).val - ((g i).val:ℤ))) with l|l
    · rw [max_eq_right l]; ring
    · rw [max_eq_left l]; ring
  simp_rw [exact_one] at a
  exact a

theorem cost_transport (P : Layout n) (Q : Layout N) (M : Match n N d)
    (hm : ∀ s, StrictMono (M.levels s)) (hr : ∀ s k, M.rev s k = false) :
    cost P Q M ≤ 2 * ∑ s, ∑ i,
      (((M.levels s (P.pos (M.a i) s)).val:ℤ)-(Q.pos (M.b i) (M.cols s)).val)^2 := by
  unfold cost
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  let f := fun i => M.levels s (P.pos (M.a i) s)
  let g := fun i => Q.pos (M.b i) (M.cols s)
  have hf : Function.Injective f :=
    fun _ _ h => M.a.injective ((P.col s).1 ((M.levels s).injective h))
  have hg : Function.Injective g :=
    fun _ _ h => M.b.injective ((Q.col (M.cols s)).1 h)
  let H := fun j => (∑ i, |left id j (f i)-left id j (g i)|)^2
  have e (k : Fin n) : mismatches P Q M s k ^ 2 = H (M.levels s k) := by
    unfold mismatches H
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [f,g,left,upperBit,coords,hr,id_eq,Bool.false_eq_true,if_false,(hm s).lt_iff_lt]
  simp_rw [e]
  exact (selected_le (M.levels s) H (fun _ => sq_nonneg _)).trans (transport f g hf hg)

end Balance.Growth
