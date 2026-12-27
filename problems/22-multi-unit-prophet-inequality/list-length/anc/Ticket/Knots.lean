import Ticket.Ratio
import Mathlib.Tactic.IntervalCases

/-! A lower bound on the prophet by three capped layers and the explicit
lists. Values of the online reward use the full Bellman recursion. -/
namespace Prophet58.Ticket.Grid
noncomputable section
open MeasureTheory Set Threshold IID Height
set_option maxHeartbeats 2400000

variable (Z : Sample) {a b c : ℝ} {l i j : ℕ}

def layers (a b c u v w x : ℝ) :=
  a*min u x + b*min v x + c*min w x

theorem prophet_test (hl : Z.size = l) (hi : i ≤ l) (hj : j ≤ l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, layers a b c (1/(l:ℝ)) ((i:ℝ)/l) ((j:ℝ)/l) (freq Z.law t) ≤
      Beta.capped (freq Z.law t) 3 2) :
    a*(Z.total 1/l) + b*(Z.total i/l) + c*(Z.total j/l) ≤ prophet Z.law 3 2 := by
  let F := Z.law
  have e (m : ℕ) (u : m ≤ l) :
      Z.total m / l ≤ integrated F ((m:ℝ)/l) := by
    rw [← hl]
    exact Z.initial_segment (by rw [hl]; exact u) le_rfl
  have p := e 1 (hl ▸ Z.nonempty)
  rw [Nat.cast_one] at p
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p ha)
    (mul_le_mul_of_nonneg_left (e i hi) hb)) (mul_le_mul_of_nonneg_left (e j hj) hc)).trans ?_
  have u := (part_int F (1/(l:ℝ))).const_mul a
  have v := (part_int F ((i:ℝ)/l)).const_mul b
  have w := (part_int F ((j:ℝ)/l)).const_mul c
  have d : Integrable (fun t => a*portion F (1/(l:ℝ)) t + b*portion F ((i:ℝ)/l) t) heights :=
    u.add v
  unfold integrated
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add u v,← integral_add d w]
  apply integral_mono (d.add w) (prophet_integrable Z.law 3 2)
  intro t
  simp only [portion, max_eq_left (show (0:ℝ) ≤ 1/l by positivity),
    max_eq_left (show (0:ℝ) ≤ i/(l:ℝ) by positivity),
    max_eq_left (show (0:ℝ) ≤ j/(l:ℝ) by positivity)]
  exact h t

theorem step (t k : ℕ) :
    online Z.law (t+1) (k+1) =
    (∑ s ∈ Finset.range Z.size, max (Z.atoms s + online Z.law t k)
      (online Z.law t (k+1))) / Z.size :=
  initial_eval _ _ _ (fun x => max (x + online Z.law t k) (online Z.law t (k+1)))

def values9 (i : ℕ) : ℝ :=
  if i = 0 then 12 else if i < 4 then 3 else if i < 7 then 2 else 0

def values10 (i : ℕ) : ℝ :=
  if i = 0 then 27 else if i < 5 then 7 else if i < 8 then 5 else 0

def nine : Sample where
  atoms := values9
  nonneg := by intro i; unfold values9; split_ifs <;> norm_num
  sorted := by
    apply antitone_nat_of_succ_le
    intro i
    unfold values9
    split_ifs <;> try omega
    all_goals norm_num <;> contradiction
  size := 9
  nonempty := by decide
  positive := by norm_num [Finset.sum_range_succ,values9]

def ten : Sample where
  atoms := values10
  nonneg := by intro i; unfold values10; split_ifs <;> norm_num
  sorted := by
    apply antitone_nat_of_succ_le
    intro i
    unfold values10
    split_ifs <;> try omega
    all_goals norm_num <;> contradiction
  size := 10
  nonempty := by decide
  positive := by norm_num [Finset.sum_range_succ,values10]

theorem online9 : online nine.law 3 2 = 67/9 := by
  have a : mean nine.law = 3 := by
    rw [Sample.mean_eq]
    norm_num [Sample.total,nine,values9,Finset.sum_range_succ]
  have b : online nine.law 2 1 = 4 := by
    rw [step nine 1 0,online_full _ 1 1 le_rfl,a,show online nine.law 1 0 = 0 by rfl]
    norm_num [nine,values9,Finset.sum_range_succ,max_def]
  rw [step nine 2 1,online_full _ 2 2 le_rfl,a,b]
  norm_num [nine,values9,Finset.sum_range_succ,max_def]

theorem online10 : online ten.law 3 2 = 17 := by
  have a : mean ten.law = 7 := by
    rw [Sample.mean_eq]
    norm_num [Sample.total,ten,values10,Finset.sum_range_succ]
  have b : online ten.law 2 1 = 9 := by
    rw [step ten 1 0,online_full _ 1 1 le_rfl,a,show online ten.law 1 0 = 0 by rfl]
    norm_num [ten,values10,Finset.sum_range_succ,max_def]
  rw [step ten 2 1,online_full _ 2 2 le_rfl,a,b]
  norm_num [ten,values10,Finset.sum_range_succ,max_def]

end
end Prophet58.Ticket.Grid
