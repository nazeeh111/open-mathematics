import WidthAverage

/-!
# Selected pairs on an active set

The ambient set of labels can be larger than the support of an interval.
Only the active labels enter the two applications of Cauchy--Schwarz.
The chosen pairs are an actual subset of the pairs of the permutation
sequence. The two counts of their contributions are derived here.
-/
namespace IrvingLeather.Prefix.Selected
open Finset IrvingLeather.Meeting
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {n : ℕ}
abbrev Grid (n : ℕ) := Finset (Label n × Label n)
variable (π : ℕ → Equiv.Perm (Fin n)) (T : ℕ)
variable (init : π 0 = Equiv.refl (Fin n)) (U : Grid n)
variable (fresh : ∀ p ∈ U, p.1 ≠ p.2)
variable (seen : ∀ p ∈ U, arrival π T p.1 p.2 ≤ T)

def picked (a b : Label n) := (a,b) ∈ U
def across (a : Label n) := univ.filter (fun b => (a,b) ∈ U)
def down (b : Label n) := univ.filter (fun a => (a,b) ∈ U)
def totalSupport := ∑ p ∈ U, #(scope π T p.1 p.2)

lemma by_rows (f : Label n → Label n → ℕ) :
    (∑ x, ∑ y ∈ across U x, f x y) = ∑ p ∈ U, f p.1 p.2 := by
  have h : ((univ : Finset (Label n)) ×ˢ (univ : Finset (Label n))).filter
      (fun p => p ∈ U) = U := by ext; simp
  conv_rhs => rw [← h]
  simp only [across,sum_filter,sum_product]

lemma by_cols (f : Label n → Label n → ℕ) :
    (∑ y, ∑ x ∈ down U y, f x y) = ∑ p ∈ U, f p.1 p.2 := by
  rw [← by_rows]
  simp only [across,down,sum_filter]
  rw [sum_comm]

theorem counts :
    (∑ x, #(across U x)) = #U ∧ (∑ y, #(down U y)) = #U := by
  exact ⟨by simpa using by_rows U (fun _ _ => 1), by simpa using by_cols U (fun _ _ => 1)⟩

lemma full_rank (t : Label n → ℕ) (a : Label n) : rank t a < n+1 :=
  Nat.lt_succ_of_le ((card_le_univ _).trans (by simp [Label]))

include init seen in
lemma in_time (a b : Label n) :
    time π T (picked U) a b ≤ T ↔ a = b ∨ (a,b) ∈ U := by
  by_cases e : a = b
  · subst b
    simp [initial π T init]
  by_cases h : (a,b) ∈ U
  · simp [time,picked,h,show arrival π T a b ≤ T from seen (a,b) h]
  · simp [time,picked,e,h]

include init seen in
lemma row_form (x : Label n) :
    W π T (picked U) x (n+1) = insert x (across U x) := by
  ext y
  simp [W,early,met,across,full_rank,in_time π T init U seen,eq_comm]

include init seen in
lemma col_form (y : Label n) :
    M π T (picked U) y (n+1) = insert y (down U y) := by
  ext x
  simp [M,early,met,down,full_rank,in_time π T init U seen]

include init in
lemma diag (x : Label n) : #(support π T (picked U) x x) = 1 := by
  simp [support,initial π T init,past]

include fresh in
lemma off (x : Label n) : x ∉ across U x ∧ x ∉ down U x := by
  have h : (x,x) ∉ U := fun hx => fresh (x,x) hx rfl
  simp [h,across,down]

lemma cost (a b : Label n) (h : (a,b) ∈ U) :
    support π T (picked U) a b = scope π T a b := by
  simp [support,time,picked,h,scope]

include init fresh seen in
lemma grid_support :
    2*((∑ x, #(across U x)^2)+(∑ y, #(down U y)^2)+4*#U) ≤
      6*totalSupport π T U := by
  have g := selected_total π T init (picked U) (fun _ => n+1) (fun _ => n+1)
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _)
    (fun _ _ _ => ⟨Nat.le_succ _,Nat.le_succ _⟩)
  have r (x : Label n) :
      (∑ y ∈ W π T (picked U) x (n+1), #(support π T (picked U) x y)) =
        1 + ∑ y ∈ across U x, #(scope π T x y) := by
    rw [row_form π T init U seen,sum_insert (off U fresh x).1,diag π T init]
    congr 1
    exact sum_congr rfl (fun y hy => congrArg card (cost π T U x y (mem_filter.mp hy).2))
  have c (y : Label n) :
      (∑ x ∈ M π T (picked U) y (n+1), #(support π T (picked U) x y)) =
        1 + ∑ x ∈ down U y, #(scope π T x y) := by
    rw [col_form π T init U seen,sum_insert (off U fresh y).2,diag π T init]
    congr 1
    exact sum_congr rfl (fun x hx => congrArg card (cost π T U x y (mem_filter.mp hx).2))
  have wr (x : Label n) : #(W π T (picked U) x (n+1))^2 =
      #(across U x)^2 + 2*#(across U x) + 1 := by
    rw [row_form π T init U seen,card_insert_of_not_mem (off U fresh x).1]
    ring
  have wc (y : Label n) : #(M π T (picked U) y (n+1))^2 =
      #(down U y)^2 + 2*#(down U y) + 1 := by
    rw [col_form π T init U seen,card_insert_of_not_mem (off U fresh y).2]
    ring
  simp only [r,c,wr,wc,sum_add_distrib,← Finset.mul_sum,(counts U).1,(counts U).2,
    sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,Fintype.card_fin] at g
  have hr : (∑ x, ∑ y ∈ across U x, #(scope π T x y)) = totalSupport π T U :=
    by_rows U (fun x y => #(scope π T x y))
  have hc : (∑ y, ∑ x ∈ down U y, #(scope π T x y)) = totalSupport π T U :=
    by_cols U (fun x y => #(scope π T x y))
  rw [hr,hc] at g
  omega

lemma active_square (Z : Finset (Label n)) (N : ℕ) (u : Label n → ℕ)
    (sub : ∀ i, u i ≠ 0 → i ∈ Z) (cap : #Z ≤ N) :
    (∑ i, u i)^2 ≤ N * ∑ i, (u i)^2 := by
  have hs : (∑ i ∈ Z, u i) = ∑ i, u i :=
    sum_subset (subset_univ _) (fun i _ h => Classical.byContradiction fun he => h (sub i he))
  rw [← hs]
  exact (sum_square Z u).trans (Nat.mul_le_mul cap
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)))

include init fresh seen in
theorem active_mass (Z : Finset (Label n)) (m P N : ℕ)
    (sub : ∀ p ∈ U, p.1 ∈ Z ∧ p.2 ∈ Z)
    (cap : #Z ≤ N) (two : #U = 2*m) (price : totalSupport π T U ≤ 2*P) :
    4*m*(m+N) ≤ 3*N*P := by
  have r := active_square Z N (fun x => #(across U x)) (by
    intro i h
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    exact (sub (i,j) (mem_filter.mp hj).2).1) cap
  have c := active_square Z N (fun y => #(down U y)) (by
    intro i h
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    exact (sub (j,i) (mem_filter.mp hj).2).2) cap
  have g := grid_support π T init U fresh seen
  rw [(counts U).1,two] at r
  rw [(counts U).2,two] at c
  rw [two] at g
  linarith only [r,c,Nat.mul_le_mul_left N g,Nat.mul_le_mul_left N price]

#print axioms grid_support
#print axioms active_mass
end
end IrvingLeather.Prefix.Selected
