import RankBlocks

/-!
# A stable obstruction to repeated partitions

For each selected symbol, the comparison column is a permutation of the
ranks that places each part in a block. Independent translations of the
blocks permit overlapping comparison intervals. Other columns of each
comparison layout are immaterial.
-/
namespace Balance.Partition
open Finset Frame
variable {n b m : ℕ}

def within (P : Layout n) (f : Fin n → Fin b) (s : Fin n) : ℤ :=
  ∑ i, ∑ j, if f i = f j then sep (coords P s) i j else 0

def move (P Q : Layout n) (f : Fin n → Fin b) (s : Fin n) (t : Fin b → ℤ) : ℤ :=
  ∑ i, |((P.pos i s).val : ℤ) - ((Q.pos i s).val + t (f i))|

private lemma products (f : Fin n → Fin b) (i j : Fin n) :
    (∑ a, mark f a i * mark f a j) =
      (if f i = f j then (b:ℤ)^2 else 0) - b := by
  have h : (∑ a, mark f a j) = 0 := by simp [mark, sum_sub_distrib]
  have e (a : Fin b) : mark f a i * mark f a j =
      (if f i = a then (b:ℤ)*mark f a j else 0) - mark f a j := by
    by_cases t : f i = a <;> simp [mark, t]
    ring
  simp_rw [e, sum_sub_distrib, h, sub_zero]
  rw [sum_ite_eq, if_pos (mem_univ _)]
  unfold mark
  by_cases t : f i = f j
  · simp [t]; ring
  · simp [t, Ne.symm t]

lemma within_cost (P : Layout n) (f : Fin n → Fin b) (hf : Balanced f) (s : Fin n) :
    2 * cost P f s + (b:ℤ)^2 * within P f s =
      (b:ℤ) * ∑ i : Fin n, ∑ j : Fin n, |(i.val:ℤ)-j.val| := by
  have eq : 2 * cost P f s = ∑ a, form (coords P s) (mark f a) (mark f a) := by
    unfold cost
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [energy_ps _ _ (zero_total f hf a), mul_sum]
    exact sum_congr rfl (fun j hj => by rw [cut_eq _ _ _ _ _ (mem_range.mp hj).le])
  have full : (∑ i, ∑ j, sep (coords P s) i j) =
      ∑ i : Fin n, ∑ j : Fin n, |(i.val:ℤ)-j.val| := by
    let p := Equiv.ofBijective _ (P.col s)
    rw [← Equiv.sum_comp p (fun i => ∑ j : Fin n, |(i.val:ℤ)-j.val|)]
    refine sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp p (fun j => |((p i).val:ℤ) - j.val|)
  rw [← full, eq]
  simp_rw [expand]
  rw [sum_comm]
  unfold within
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← mul_sum, products]
  split <;> ring

lemma within_move (P Q : Layout n) (f : Fin n → Fin b)
    (hf : ∀ a, #{i | f i = a} = m) (s : Fin n) (t : Fin b → ℤ) :
    within P f s ≤ within Q f s + 2*((m:ℤ)-1)*move P Q f s t := by
  let e (i : Fin n) := |((P.pos i s).val:ℤ) - ((Q.pos i s).val + t (f i))|
  let c (i j : Fin n) := (if f j = f i then e i else 0) - (if j = i then e i else 0)
  have hc (i : Fin n) : ∑ j, c i j = ((m:ℤ)-1)*e i := by
    simp [c,sum_sub_distrib,← sum_filter,hf,sub_mul]
  have each (i j : Fin n) :
      (if f i = f j then sep (coords P s) i j else 0) ≤
      (if f i = f j then sep (coords Q s) i j else 0) + c i j + c j i := by
    by_cases same : i = j
    · subst j; simp [sep,c]
    by_cases group : f i = f j
    · simp only [group,c,e,sep,coords,same,Ne.symm same, if_true, if_false]
      simp only [abs_eq_max_neg]
      omega
    · simp [c,same,Ne.symm same,group,Ne.symm group]
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => each i j
  have h2 : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := sum_comm
  simp only [sum_add_distrib,h2,hc,← mul_sum] at h
  unfold within move
  unfold e at h
  linarith only [h]

theorem move_cost (P Q : Layout n) (f : Fin n → Fin b) (hn : n = b*m)
    (hf : ∀ a, #{i | f i = a} = m) (s : Fin n) (t : Fin b → ℤ) :
    cost Q f s ≤ cost P f s + (b:ℤ)^2*(m-1)*move P Q f s t := by
  have hh : Balanced f := fun a => by rw [hf a, hn]
  linarith only [within_cost P f hh s,within_cost Q f hh s,
    mul_le_mul_of_nonneg_left (within_move P Q f hf s t) (sq_nonneg (b:ℤ))]

/-- The internal centered sum alone detects repeated partitions. -/
theorem stable_internal (P : Layout n) (f : Fin n → Fin b) (hb : 0 < b)
    (hm : 0 < m) (hn : n = b*m) (hf : ∀ a, #{i | f i = a} = m)
    (S : Finset (Fin n)) (Q : Fin n → Layout n) (t : Fin n → Fin b → ℤ)
    (hs : ∀ s ∈ S, InBlocks (Q s) f m s) :
    (n:ℤ)*(m-1)*(b-1)*((S.card:ℤ)*(m+1)-n) ≤
      -internal P f + 6*(m-1)*(∑ s ∈ S, move P (Q s) f s (t s)) := by
  have hh : Balanced f := fun a => by rw [hf a, hn]
  have h := sum_le_sum (s := Sᶜ) fun s _ => single_floor P f hn s
  have e := sum_add_sum_compl S (cost P f)
  rw [sum_cost P f hh] at e
  have hl : S.card ≤ n := by simpa using S.card_le_univ
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub hl,
    ← mul_sum] at h
  have u := identity P f hh
  have h1 := sum_le_sum (s := S) fun s _ => move_cost P (Q s) f hn hf s (t s)
  simp only [sum_add_distrib, ← mul_sum] at h1
  have he : 6*(∑ s ∈ S, cost (Q s) f s) =
      S.card * ((n:ℤ)*b*((n:ℤ)^2-1-b*((m:ℤ)^2-1))) := by
    rw [mul_sum]
    rw [sum_congr rfl (fun s h => marked_cost (Q s) f hn hm hf s (hs s h)),
      sum_const, nsmul_eq_mul]
  have hcast : (n:ℤ)=b*(m:ℤ) := by exact_mod_cast hn
  rw [hcast] at u he h ⊢
  apply le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < (b:ℤ)) 2)
  linarith only [h,e,u,h1,he]

theorem stable_blocks (P : Layout n) (f : Fin n → Fin b) (hb : 0 < b)
    (hm : 0 < m) (hn : n = b*m) (hf : ∀ a, #{i | f i = a} = m)
    (S : Finset (Fin n)) (Q : Fin n → Layout n) (t : Fin n → Fin b → ℤ)
    (hs : ∀ s ∈ S, InBlocks (Q s) f m s) :
    (n:ℤ)*(m-1)*(b-1)*((S.card:ℤ)*(m+1)-n) ≤
      P.triple + 6*(m-1)*(∑ s ∈ S, move P (Q s) f s (t s)) := by
  have h : |internal P f| ≤ P.triple := selection P (fun i j => f i = f j)
  exact (stable_internal P f hb hm hn hf S Q t hs).trans
    (add_le_add_right ((neg_le_abs (internal P f)).trans h) _)

lemma internal_low (P : Layout n) (f : Fin n → Fin b)
    (hf : ∀ a, #{i | f i = a} = m) (hc : n % 3 = 1) (hw : P.window) :
    -internal P f ≤ 2*(n:ℤ)*(m-1) := by
  have each (i j : Fin n) :
      (if f i = f j then residual P i j else 0) ≥
      (if f j = f i then (-2:ℤ) else 0) + (if j = i then 2 else 0) := by
    by_cases h : j = i
    · subst j; simp [residual]
    by_cases e : f i = f j
    · simp only [e,residual,h, if_true, if_false, Layout.centered]
      have := (low_arith hc).1
      rcases hw i j (Ne.symm h) with eq|eq <;> rw [eq] <;> omega
    · simp [h,e,Ne.symm e]
  have row (i : Fin n) : -2*((m:ℤ)-1) ≤ ∑ j, if f i = f j then residual P i j else 0 := by
    refine le_trans ?_ (sum_le_sum fun j _ => each i j)
    rw [sum_add_distrib, ← sum_filter, sum_const, hf, nsmul_eq_mul]
    simp
    linarith
  have z := sum_le_sum (s := univ) fun i _ => row i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at z
  unfold internal
  linarith only [z]

theorem window_blocks (P : Layout n) (f : Fin n → Fin b) (hb : 0 < b)
    (hm : 1 < m) (hn : n = b*m) (hf : ∀ a, #{i | f i = a} = m)
    (hc : n % 3 = 1) (hw : P.window) (S : Finset (Fin n))
    (Q : Fin n → Layout n) (t : Fin n → Fin b → ℤ)
    (hs : ∀ s ∈ S, InBlocks (Q s) f m s) :
    (n:ℤ)*(b-1)*((S.card:ℤ)*(m+1)-n) ≤
      2*(n:ℤ) + 6*(∑ s ∈ S, move P (Q s) f s (t s)) := by
  have h := stable_internal P f hb (by omega : 0 < m) hn hf S Q t hs
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (m:ℤ)-1 by omega)
  linarith only [h,internal_low P f hf hc hw]

theorem respect_limit (P : Layout n) (f : Fin n → Fin b) (hb : 2 < b)
    (hm : 1 < m) (hn : n = b*m) (hf : ∀ a, #{i | f i = a} = m)
    (hc : n % 3 = 1) (hw : P.window) (S : Finset (Fin n))
    (hs : ∀ s ∈ S, InBlocks P f m s) : S.card < b := by
  have h := window_blocks P f (by omega : 0 < b) hm hn hf hc hw S
    (fun _ => P) (fun _ _ => 0) hs
  simp [move] at h
  have hpos : 0 < (n:ℤ) := by omega
  have e : (n:ℤ) = b*(m:ℤ) := by exact_mod_cast hn
  by_contra! hh
  have d : (b:ℤ) ≤ S.card*(m+1:ℤ)-n := by
    have z := mul_le_mul_of_nonneg_right (show (b:ℤ) ≤ S.card by omega)
      (show 0 ≤ (m:ℤ)+1 by omega)
    linarith
  have w : (3:ℤ) ≤ (b-1:ℤ)*(S.card*(m+1:ℤ)-n) := by
    have u := mul_le_mul (show (1:ℤ) ≤ b-1 by omega) (show (3:ℤ) ≤ _ from
      le_trans (by omega) d) (by decide) (show (0:ℤ) ≤ b-1 by omega)
    linarith only [u]
  linarith only [mul_le_mul_of_nonneg_left w hpos.le,h,hpos]

end Balance.Partition
