import HalfCuts
import Partition

/-!
# Integral costs of cutting a partition into equal parts

For every unmarked symbol the integrality of the part counts contributes
a definite amount of cut energy. The total energy bound then constrains
any selected symbols, even without assumptions on their orderings.
-/
namespace Balance.Partition
open Finset Frame
variable {n b m : ℕ}

/-- Row counts by part, after exposing the first j ranks of symbol s. -/
def tally (P : Layout n) (f : Fin n → Fin b) (s : Fin n) (j : ℕ) (a : Fin b) : ℤ :=
  ∑ i, if (P.pos i s).val < j then (if f i = a then 1 else 0) else 0

def cost (P : Layout n) (f : Fin n → Fin b) (s : Fin n) : ℤ :=
  ∑ j ∈ range n, ∑ a, ((b:ℤ)*tally P f s j a-j)^2

lemma count_all (P : Layout n) (f : Fin n → Fin b) (s : Fin n) (j : ℕ)
    (hj : j ≤ n) : ∑ a, tally P f s j a = j := by
  unfold tally
  rw [sum_comm, ← before_card (P.col s) j hj]
  apply sum_congr rfl
  intro i _
  by_cases h : (P.pos i s).val < j <;> simp [h]

lemma cut_eq (P : Layout n) (f : Fin n → Fin b) (s : Fin n) (a : Fin b)
    (j : ℕ) (hj : j ≤ n) :
    ps (coords P s) (mark f a) j = (b:ℤ)*tally P f s j a-j := by
  have e (i : Fin n) :
      (if (coords P s i).val < j then mark f a i else 0) =
        (b:ℤ)*(if (P.pos i s).val < j then (if f i = a then 1 else 0) else 0) -
        (if (P.pos i s).val < j then 1 else 0) := by
    unfold mark coords
    split_ifs <;> ring
  simp only [ps, tally, e, sum_sub_distrib, ← mul_sum, before_card (P.col s) j hj]

lemma sum_cost (P : Layout n) (f : Fin n → Fin b) (hf : Balanced f) :
    ∑ s, cost P f s = energy P f := by
  have e (s : Fin n) (a : Fin b) :
      (∑ j ∈ range n, ((b:ℤ)*tally P f s j a-j)^2) =
      ∑ k, (∑ i, left (coords P s) k i * mark f a i)^2 := by
    have h := (energy_ps (coords P s) _ (zero_total f hf a)).symm.trans
      (cuts (coords P s) _ (zero_total f hf a))
    rw [← mul_sum, ← mul_sum] at h
    have eq : (∑ j ∈ range n, ((b:ℤ)*tally P f s j a-j)^2) =
        ∑ j ∈ range n, ps (coords P s) (mark f a) j ^ 2 := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [cut_eq P f s a j (le_of_lt (mem_range.mp hj))]
    rw [eq]
    linarith only [h]
  unfold cost energy
  rw [sum_comm (s := (univ : Finset (Fin b)))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => e s a

/-- The least sum of squares at a cut with integral counts. -/
lemma cut_floor (z : Fin b → ℤ) (j : ℕ) (hz : ∑ i, z i = j) :
    (b:ℤ)*(j%b:ℕ)*(b-(j%b:ℕ) : ℤ) ≤ ∑ i, ((b:ℤ)*z i-j)^2 := by
  let r := ((j%b : ℕ) : ℤ)
  let d := fun i => z i - (j/b : ℕ)
  have de : (j:ℤ) = r + (b:ℤ)*(j/b : ℕ) := by
    unfold r
    exact_mod_cast (Nat.mod_add_div j b).symm
  have dd : ∑ i, d i = r := by
    simp only [d, sum_sub_distrib, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [de]
  have e (i : Fin b) :
      ((b:ℤ)^2-2*b*r)*d i + r^2 ≤ ((b:ℤ)*z i-j)^2 := by
    have h : 0 ≤ d i * (d i - 1) := by
      rcases le_or_gt (d i) 0 with hd|hd
      · exact mul_nonneg_of_nonpos_of_nonpos hd (by omega)
      · exact mul_nonneg hd.le (by omega)
    have h' := mul_nonneg (sq_nonneg (b:ℤ)) h
    have eq : (b:ℤ)*z i-j = (b:ℤ)*d i-r := by unfold d; linarith only [de]
    rw [eq]
    linarith only [h']
  have hh := sum_le_sum (s := univ) fun i _ => e i
  simp only [sum_add_distrib,← mul_sum,dd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change (b:ℤ)*r*(b-r) ≤ _
  linarith only [hh]

lemma saw (b : ℕ) :
    6 * (∑ j ∈ range b, (j:ℤ)*(b-j)) = (b:ℤ)*((b:ℤ)^2-1) := by
  have tri (l : ℕ) : 2 * (∑ j ∈ range l, (j:ℤ)) = (l:ℤ)*(l-1) := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ]; push_cast; linarith
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    push_cast
    have e (j : ℕ) : (j:ℤ)*((b:ℤ)+1-j) = j*((b:ℤ)-j)+j := by ring
    simp_rw [e, sum_add_distrib]
    linarith [tri b]

lemma round_total (b m : ℕ) :
    6 * (∑ j ∈ range (b*m), (b:ℤ)*(j%b:ℕ)*(b-(j%b:ℕ) : ℤ)) =
      (b:ℤ)*m*b*((b:ℤ)^2-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add]
    have e : (∑ j ∈ range b, (b:ℤ)*((b*m+j)%b:ℕ)*(b-((b*m+j)%b:ℕ) : ℤ)) =
        (b:ℤ) * (∑ j ∈ range b, (j:ℤ)*(b-j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have h : (b*m+j)%b = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      rw [h, mul_assoc]
    rw [e]
    rw [Nat.cast_succ]
    linarith only [ih,congrArg (fun x => (b:ℤ)*x) (saw b)]

theorem single_floor (P : Layout n) (f : Fin n → Fin b) (hm : n = b*m) (s : Fin n) :
    (n:ℤ)*b*((b:ℤ)^2-1) ≤ 6 * cost P f s := by
  have h := sum_le_sum (s := range n) (fun j hj =>
    cut_floor (tally P f s j) j (count_all P f s j (mem_range.mp hj).le))
  have e : 6 * (∑ j ∈ range n, (b:ℤ)*(j%b:ℕ)*(b-(j%b:ℕ) : ℤ)) =
      (n:ℤ)*b*((b:ℤ)^2-1) := by rw [hm, Nat.cast_mul]; exact round_total b m
  rw [← e]
  exact mul_le_mul_of_nonneg_left h (by decide)

/-- A simultaneous upper bound on the costs at any selected symbols. -/
theorem selected_cost (P : Layout n) (f : Fin n → Fin b) (hf : Balanced f)
    (hm : n = b*m) (S : Finset (Fin n)) :
    6 * (∑ s ∈ S, cost P f s) + ((n:ℤ)-S.card)*(n*b*((b:ℤ)^2-1)) ≤
      (n:ℤ)^2*(n+1)*b*(b-1) + (b:ℤ)^2*P.triple := by
  have h := sum_le_sum (s := Sᶜ) fun s _ => single_floor P f hm s
  have e := sum_add_sum_compl S (cost P f)
  rw [sum_cost P f hf] at e
  have hl : S.card ≤ n := by simpa using S.card_le_univ
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub hl,
    ← mul_sum] at h
  have u := neg_le_of_abs_le (bound P f hf)
  linarith only [h,e,u]

end Balance.Partition
