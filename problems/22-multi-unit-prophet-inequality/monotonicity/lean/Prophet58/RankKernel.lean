import Prophet58.RankFloor
import Prophet58.RankLower

/-! Express the projection by probabilities summing to one. Conditional
on the word, delete one rejection. Each price test uses the same law. -/
namespace Prophet58.Rank
noncomputable section
open Finset

variable {M j : ℕ} {cap : ℝ} {t : Tree}

def prob (M : ℕ) (t : Tree) (l : Bits) (i : ℕ) := law M t l i / M

def variation (M : ℕ) (t : Tree) :=
  avg t fun l => (∑ i ∈ range M, |prob M t l i - 1/M|) / 2

def payoff (M j : ℕ) (t : Tree) (q : ℝ) (A : Test) :=
  avg t fun l => ∑ i ∈ range M, prob M t l i * score q A j (M-1) (erase i M l)

theorem avg_div (t : Tree) (F : Bits → ℝ) (x : ℝ) :
    avg t (fun l => F l / x) = avg t F / x := by
  induction t generalizing F with
  | full | forced => rfl
  | step p w z s r hs hr =>
    rw [avg,avg,hs (fun l => F (true::l)),hr (fun l => F (false::l))]
    unfold mix
    ring

theorem probabilities (hm : 2 ≤ M) (a : Legal M cap M M t) (u : Fits j M t)
    (l : Bits) (h : Path t l) :
    Word j M l ∧ (∑ i ∈ range M, prob M t l i) = 1 ∧
    ∀ i, i < M → 0 ≤ prob M t l i ∧ Word j (M-1) (erase i M l) := by
  have s : State M 0 0 (law M t l) := normalized hm a (root M) h
  have z : 0 < M := by omega
  refine ⟨h.word u,?_,fun i hi => ⟨div_nonneg (s.nonneg i) (by positivity),
    (h.word u).deleted hi⟩⟩
  simp only [prob,← Finset.sum_div]
  rw [← mass,s.total,sub_zero,div_self (Nat.cast_pos.mpr z : (0:ℝ)<M).ne']

theorem variation_eq (M : ℕ) (t : Tree) : variation M t = tv M t := by
  unfold variation tv prob distance
  simp only [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) M),
    ← Finset.sum_div,div_div,mul_comm (M:ℝ) 2]
  exact avg_div t (fun l => distance M (law M t l)) (2*M)

theorem payoff_eq (M j : ℕ) (t : Tree) (q : ℝ) (A : Test) :
    payoff M j t q A = projected M q A j M M (fun _ => 0) t / M := by
  unfold projected payoff
  rw [← avg_div]
  congr 1
  funext l
  unfold fee
  rw [Finset.sum_div]
  refine sum_congr rfl (fun i hi => ?_)
  rw [cell,if_pos (mem_range.mp hi),prob,law,div_mul_eq_mul_div]

theorem price_bound (hm : 2 ≤ M) (a : Legal M cap M M t) (u : Fits j M t)
    (q : ℝ) (A : Test) :
    shorter M q M t / M ≤ payoff M j t q A := by
  have h := dominate hm a u (root M) (by omega) q A
  rw [credit,if_neg (by omega : M≠0),add_zero] at h
  rw [payoff_eq]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end
end Prophet58.Rank
