import Direct.PrimeFees
import Direct.PrimeCover

/-! The weighted bound with base a+2. All charges are summed over
the given family of distinct prime patterns of both signs. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1600000
variable {I J : Type} [DecidableEq I] {D B : Finset I} {o : Input I} {f : Fn I}
    {P : J → Finset I} {x : J → Input I} {A : Finset J} {q : ℝ}
    {a w : ℕ} {b : Prices f B o}

omit [DecidableEq I] in
theorem triple (A : Finset J) (B : Finset I) (g : J → I → I → ℝ) :
    (∑ t ∈ A, ∑ i ∈ B, ∑ j ∈ B, g t i j) = ∑ i ∈ B, ∑ j ∈ B, ∑ t ∈ A, g t i j := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem allocated (b : Prices f B o) (ok : Valid A P x f) (qp : 0 < q) :
    total q A P ≤ (∑ i ∈ B, b.line P x q A i) + ∑ i ∈ B, ∑ j ∈ B, b.edgeCost P x q A i j := by
  calc
    total q A P ≤ ∑ t ∈ A, weightP q (P t) * b.payment (P t) (x t) := by
      apply sum_le_sum
      intro t ht
      exact (mul_one _).symm.le.trans
        (mul_le_mul_of_nonneg_left (b.covered (ok.2 _ ht).1) (weightP_nonneg qp _))
    _ = _ := by
      simp only [Prices.payment,mul_add,mul_sum,sum_add_distrib,Prices.line,Prices.edgeCost,pay]
      exact congrArg₂ (· + ·) sum_comm
        (triple A B (fun t i j => weightP q (P t)*b.supplement (P t) (x t) i j))

variable [Fintype I]

theorem Ledger.sum (h : Ledger q D b A P x) : total q A P ≤ 1 := by
  have pos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr b.top.ne)
  have qp : 0 < q := by linarith only [pos,h.room]
  have a := sum_le_sum (s := B) (fun i hi => h.line_cap hi)
  have p := sum_le_sum (s := B) (fun i hi =>
    sum_le_sum (s := B) (fun j hj => h.together hi hj))
  simp only [sum_const,nsmul_eq_mul,← sum_mul] at a
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at p
  have sw : (∑ i ∈ B, ∑ j ∈ B, b.edgeCost P x q A j i) =
    ∑ i ∈ B, ∑ j ∈ B, b.edgeCost P x q A i j := sum_comm
  rw [sw] at p
  have bound := mul_le_mul_of_nonneg_right (allocated b h.valid qp) pos.le
  have enough : total q A P ≤ (1/q)*((B.card:ℝ)+4/3) + (B.card:ℝ)*(1/q)^2*(2/3) := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [a,p,bound]
  have room : ((B.card:ℝ)+2)*(1/q) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one qp]
    exact h.room
  have c : (B.card:ℝ)*(1/q) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one qp]
    linarith only [h.room]
  linarith only [enough,room,mul_le_mul_of_nonneg_right c (one_div_pos.mpr qp).le]

theorem by_dimension (I : Type) [DecidableEq I] [Fintype I] (n : ℕ) : Earlier I n := by
  induction n with
  | zero =>
    intro D f a q small
    omega
  | succ n ih =>
    intro D f a q small data low ok
    have prev : Earlier I D.card := by
      intro U g d r size
      exact ih (show U.card < n by omega)
    intro J A P x valid
    by_cases flat : Flat f
    · exact flat_mass flat q valid
    obtain ⟨B,cap,top⟩ := highest low flat
    by_cases little : B.card ≤ 2
    · have h : 2*(B.card:ℝ) ≤ q := by
        have u : (B.card:ℝ) ≤ a := by exact_mod_cast cap
        have v : (B.card:ℝ) ≤ 2 := by exact_mod_cast little
        rcases ok with b|b
        · linarith only [u,v,b]
        have e : (a:ℝ) ≤ 1 := by exact_mod_cast b.1
        linarith only [e,u,b.2]
      exact branch_small prev data low ok top h valid
    obtain ⟨y,normal⟩ := origin top
    obtain ⟨prices⟩ := choose_prices top (by omega) normal
    exact Ledger.sum (b := prices) ⟨prev,data,ok.above cap (by omega),valid⟩

theorem sharp (low : Low a f) (ok : Fits a q) : Upper q f := by
  have domain : Uses univ f := fun x y same =>
    congrArg f (funext fun i => same _ (mem_univ i))
  intro J A P x valid
  exact by_dimension I ((univ : Finset I).card+1) (Nat.lt_succ_self _) domain low ok valid

theorem weighted (low : Low a f) (v : Valid A P x f) :
    (∑ j ∈ A, (1/((a:ℝ)+2))^(P j).card) ≤ 1 := sharp low (Or.inl le_rfl) v

theorem count_sharp (low : Low a f) (v : Valid A P x f)
    (width : ∀ j ∈ A, (P j).card ≤ w) :
    A.card ≤ (a+2)^w := by
  let q := (a:ℝ)+2
  have one : 1 ≤ q := by unfold q; linarith only [Nat.cast_nonneg (α := ℝ) a]
  have pos : 0 < q := lt_of_lt_of_le (by norm_num) one
  have each : ∀ j ∈ A, 1 ≤ (1/q)^(P j).card * q^w := by
    intro j hj
    have u := pow_le_pow_right₀ one (width j hj)
    exact calc
      1 = (1/q)^(P j).card * q^(P j).card := by
        rw [← mul_pow,one_div_mul_cancel pos.ne',one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left u (weightP_nonneg pos _)
  have g := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_mul] at g
  have bound : (A.card:ℝ) ≤ q^w :=
    g.trans ((mul_le_mul_of_nonneg_right (weighted low v) (pow_nonneg pos.le _)).trans_eq (one_mul _))
  unfold q at bound
  exact_mod_cast bound

end Direct.Primes
