import HalfCuts

/-!
# Counting crossings of cuts in one column

Each cut separates a low and a high set of rows. The permutation
of rows need not be one cycle for this calculation.
-/

namespace Balance.Rotation
open Finset
variable {n : ℕ}

def bit (x : Fin n) (l : ℕ) : ℤ := if x.val < l then 1 else 0

def crossings (f : Fin n → Fin n) (T : Equiv.Perm (Fin n)) (l : ℕ) : ℤ :=
  ∑ i, |bit (f i) l-bit (f (T i)) l|

def variation (f : Fin n → Fin n) (T : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i, |((f i).val : ℤ)-(f (T i)).val|

lemma bit_total (x : Fin n) :
    ∑ k ∈ range n, bit x k = (n:ℤ)-1-x.val := by
  have hc : (range n).filter (fun k => k ≤ x.val) = range (x.val+1) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  have he (k : ℕ) : bit x k = 1-(if k ≤ x.val then 1 else 0) := by
    unfold bit; split_ifs <;> omega
  simp only [he, sum_sub_distrib, ← sum_filter, hc, sum_const, card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  ring

lemma distance_cuts (x y : Fin n) :
    |(x.val:ℤ)-y.val| = ∑ k ∈ range n, |bit x k-bit y k| := by
  by_cases h : x.val ≤ y.val
  · have e (k : ℕ) : 0 ≤ bit x k-bit y k := by unfold bit; split_ifs <;> omega
    simp_rw [fun k => abs_of_nonneg (e k)]
    rw [sum_sub_distrib,bit_total,bit_total,abs_eq_max_neg]
    omega
  · have e (k : ℕ) : bit x k-bit y k ≤ 0 := by unfold bit; split_ifs <;> omega
    simp_rw [fun k => abs_of_nonpos (e k)]
    rw [sum_neg_distrib,sum_sub_distrib,bit_total,bit_total,abs_eq_max_neg]
    omega

theorem variation_cuts (f : Fin n → Fin n) (T : Equiv.Perm (Fin n)) :
    variation f T = ∑ k ∈ range n, crossings f T k := by
  unfold variation crossings
  simp_rw [distance_cuts]
  rw [sum_comm]

lemma overlap (w : Fin n → ℤ) (hw : ∀ i, w i = 0 ∨ w i = 1)
    (T : Equiv.Perm (Fin n)) :
    (∑ i, |w i - w (T i)|) =
      2*(∑ i, w i)-2*(∑ i, w i*w (T i)) := by
  have e (i : Fin n) : |w i-w (T i)| = w i+w (T i)-2*(w i*w (T i)) := by
    rcases hw i with h|h <;> rcases hw (T i) with k|k <;> norm_num [h,k]
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp T w,← mul_sum]
  ring

/-- Each of the specified internal edges saves two crossings. -/
lemma saved (w : Fin n → ℤ) (hw : ∀ i, w i = 0 ∨ w i = 1)
    (T : Equiv.Perm (Fin n)) (g : ℕ → Fin n) (r : ℕ)
    (hi : Set.InjOn g ↑(range r)) (hp : ∀ j < r, w (g j) = 1 ∧ w (T (g j)) = 1) :
    (∑ i, |w i - w (T i)|) ≤ 2*(∑ i, w i)-2*r := by
  have eq : (∑ i ∈ (range r).image g, w i*w (T i)) = (r:ℤ) := by
    rw [sum_image hi]
    calc
      _ = ∑ _ ∈ range r, (1:ℤ) := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨h,k⟩ := hp j (mem_range.mp hj)
        simp [h,k]
      _ = _ := by simp
  have h : (r:ℤ) ≤ ∑ i, w i*w (T i) := by
    rw [← eq]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
    intro i _ _
    rcases hw i with h|h <;> rcases hw (T i) with k|k <;> norm_num [h,k]
  rw [overlap w hw T]
  omega

def PathBounds (f : Fin n → Fin n) (T : Equiv.Perm (Fin n)) : Prop :=
  (∀ l < n, ∃ g : ℕ → Fin n, Set.InjOn g ↑(range (l/2)) ∧
    ∀ j < l/2, (f (g j)).val < l ∧ (f (T (g j))).val < l) ∧
  (∀ l < n, ∃ g : ℕ → Fin n, Set.InjOn g ↑(range ((n-l)/2-1)) ∧
    ∀ j < (n-l)/2-1, l ≤ (f (g j)).val ∧ l ≤ (f (T (g j))).val)

theorem run_estimate (f : Fin n → Fin n) (hf : Function.Bijective f)
    (T : Equiv.Perm (Fin n)) (hp : PathBounds f T) {l : ℕ} (hl : l < n) :
    crossings f T l ≤ 2*(l:ℤ)-2*↑(l/2) ∧
    crossings f T l ≤ 2*((n:ℤ)-l)-2*↑((n-l)/2-1) := by
  have e : (∑ i, bit (f i) l) = (l:ℤ) := Frame.before_card hf _ hl.le
  constructor
  · obtain ⟨g,hi,hg⟩ := hp.1 l hl
    have hb (i : Fin n) : bit (f i) l = 0 ∨ bit (f i) l = 1 := by
      unfold bit; split <;> simp
    rw [← e]
    apply saved _ hb T g (l/2) hi
    intro j hj
    have h := hg j hj
    simp [bit,h.1,h.2]
  · obtain ⟨g,hi,hg⟩ := hp.2 l hl
    let w (i : Fin n) := 1-bit (f i) l
    have hb (i : Fin n) : w i = 0 ∨ w i = 1 := by
      unfold w bit; split <;> simp
    have hw : ∑ i, w i = (n:ℤ)-l := by
      simp [w, sum_sub_distrib,e]
    have hc : crossings f T l = ∑ i, |w i-w (T i)| := by
      apply sum_congr rfl
      intro i _
      unfold w
      rw [show 1-bit (f i) l-(1-bit (f (T i)) l) =
        -(bit (f i) l-bit (f (T i)) l) by ring, abs_neg]
    rw [hc, ← hw]
    apply saved w hb T g _ hi
    intro j hj
    have h := hg j hj
    simp [w, bit, not_lt.mpr h.1, not_lt.mpr h.2]

end Balance.Rotation
