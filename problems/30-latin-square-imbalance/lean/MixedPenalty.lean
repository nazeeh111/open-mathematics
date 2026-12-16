import Equality

/-! A penalty estimate for two systems of row pairs, each specified
by a permutation with no cycles of length one or two. The estimate
allows arbitrary integer comparison tables. -/

namespace Balance.Mixed
open Finset
variable {n : ℕ}

def positions (P : Layout n) (i s : Fin n) : ℤ := (P.pos i s).val

def along (Q : Fin n → Fin n → ℤ) (e : Equiv.Perm (Fin n)) :=
  ∑ i, ∑ s, |Q i s - Q (e i) s|

def edit (X Y : Fin n → Fin n → ℤ) :=
  ∑ i, ∑ s, |X i s - Y i s|

def Long (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, e i ≠ i ∧ e (e i) ≠ i

lemma move (X Y : Fin n → Fin n → ℤ) (e : Equiv.Perm (Fin n)) :
    along X e ≤ along Y e + 2*edit X Y := by
  have h : ∑ i, ∑ s, |X (e i) s - Y (e i) s| = edit X Y :=
    Equiv.sum_comp e (fun i => ∑ s, |X i s - Y i s|)
  rw [two_mul, ← h]
  conv_rhs => rhs; lhs; rw [h]
  unfold along edit
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun s _ => ?_
  simp only [abs_eq_max_neg]
  omega

private lemma two_sides {e : Equiv.Perm (Fin n)} (he : Long e)
    (f : Fin n → Fin n → ℤ) (hn : ∀ i j, 0 ≤ f i j)
    (hs : ∀ i j, f i j = f j i) :
    2*(∑ i, f i (e i)) ≤ ∑ i, ∑ j, f i j := by
  have h : (∑ i, f i (e.symm i)) = ∑ i, f i (e i) := by
    rw [← Equiv.sum_comp e (fun i => f i (e.symm i))]
    simp only [Equiv.symm_apply_apply]
    exact sum_congr rfl fun i _ => hs _ _
  have hrow (i : Fin n) : f i (e i) + f i (e.symm i) ≤ ∑ j, f i j := by
    have ne : e i ≠ e.symm i := by
      intro eq
      apply (he i).2
      rw [eq, Equiv.apply_symm_apply]
    calc
      _ = ∑ j, ((if j = e i then f i j else 0) +
          (if j = e.symm i then f i j else 0)) := by simp [sum_add_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        have := hn i j
        split_ifs with a b
        · exact False.elim (ne (a.symm.trans b))
        all_goals omega
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hrow i)
  rw [sum_add_distrib, h, ← two_mul] at hh
  exact hh

def above (P : Layout n) (i j : Fin n) :=
  if j = i then (0 : ℤ) else 6*max 0 (P.D i j - low n - 2)

def below (P : Layout n) (i j : Fin n) :=
  if j = i then (0 : ℤ) else 12*max 0 (low n - P.D i j)

private lemma total (P : Layout n) (hm : n % 3 = 1) :
    (∑ i, ∑ j, above P i j) + (∑ i, ∑ j, below P i j) = P.totalSlack := by
  unfold Layout.totalSlack
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold above below
  split
  · simp
  · obtain ⟨x,hx⟩ := P.even_distance i j
    obtain ⟨ha, k, hk⟩ := low_arith hm
    unfold slack Layout.centered
    rw [abs_eq_max_neg]
    omega

theorem weighted (P : Layout n) (hm : n % 3 = 1)
    {u v : Equiv.Perm (Fin n)} (hu : Long u) (hv : Long v) :
    4*(3*along (positions P) u - 2*along (positions P) v - n*(low n + 6))
      ≤ P.totalSlack := by
  have a := two_sides hu (above P)
    (by intro i j; unfold above; split <;> omega)
    (by intro i j; unfold above; simp only [P.symmetric i j, eq_comm (a := j) (b := i)])
  have b := two_sides hv (below P)
    (by intro i j; unfold below; split <;> omega)
    (by intro i j; unfold below; simp only [P.symmetric i j, eq_comm (a := j) (b := i)])
  have point (i : Fin n) :
      4*(3*P.D i (u i) - 2*P.D i (v i) - (low n + 6)) ≤
          2 * above P i (u i) + 2 * below P i (v i) := by
    rw [above, if_neg (hu i).1, below, if_neg (hv i).1]
    omega
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => point i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  change 4*(3*(∑ i, P.D i (u i)) - 2*(∑ i, P.D i (v i)) - n*(low n + 6)) ≤ _
  rw [← total P hm, mul_add (n : ℤ) (low n) 6]
  exact hs.trans (add_le_add a b)

theorem robust (P : Layout n) (hm : n % 3 = 1)
    {u v : Equiv.Perm (Fin n)} (hu : Long u) (hv : Long v) (Q : Fin n → Fin n → ℤ)
    (h : (n:ℤ)*(((n:ℤ)+1)^2-13) ≤ 3*(3*along Q u - 2*along Q v)) :
    9 * P.imbalance - 4*(n : ℚ)*(n-1) + 20 * edit (positions P) Q ≥
      2*(n : ℚ)*(n-28)/3 := by
  have mv := move (positions P) Q v
  have mu := move Q (positions P) u
  have he : edit Q (positions P) = edit (positions P) Q :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => abs_sub_comm _ _
  rw [he] at mu
  have ht := weighted P hm hu hv
  have ha := congrArg (fun x : ℤ => (n : ℤ)*x) (low_arith hm).1
  dsimp only at ha
  have rel : 4*(n : ℤ)*(n-28) ≤ 3*P.totalSlack + 120*edit (positions P) Q := by
    linarith only [h, mu, mv, ht, ha]
  rw [P.slack_identity] at rel
  have rat : 4*(n : ℚ)*(n-28) ≤ 3*(6*(P.triple : ℚ)-8*n*((n:ℚ)-1)) +
      120*(edit (positions P) Q : ℚ) := by exact_mod_cast rel
  unfold Layout.imbalance
  linarith only [rat]

end Balance.Mixed
