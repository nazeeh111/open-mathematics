import Direct.RuleSide
import Direct.RuleRates

/-! Realize the initial two pins and both supplementary charges
at one index. The two possible signs share a single allowance. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] {D B P : Finset I} {f : Fn I} {o x : Input I}
  {h : ℕ} {q A C : ℝ} {u : ℕ → ℝ}

structure Budget (D : Finset I) (h : ℕ) (q A C : ℝ) (u : ℕ → ℝ)
    (b : Prices f B o) : Prop where
  data : Uses D f
  rates : Rates B.card q u A C
  side : Side I B.card h q u

variable {b : Prices f B o} {i j : I}

def leftCost (b : Prices f B o) (u : ℕ → ℝ) (i : I) :=
  if rank f B o i = B.card then 1 else u (b.len i)

def rightCost (u : ℕ → ℝ) (r : ℕ) := if r = 1 then u 1 else 0

def leftTest (b : Prices f B o) (i : I) : Test I :=
  fun P x => (i ∈ P ∧ x i = o i) ∧ (rank f B o i = B.card ∨ b.extra P x i false)

def rightTest (b : Prices f B o) (i : I) : Test I :=
  fun P x => (i ∈ P ∧ x i ≠ o i) ∧ (rank f B o i = 1 ∧ b.extra P x i true)

def baseLeft (o : Input I) (i : I) : Test I := fun P x => i ∈ P ∧ x i = o i
def baseRight (o : Input I) (i : I) : Test I := fun P x => i ∈ P ∧ x i ≠ o i

namespace Budget

variable (z : Budget D h q A C u b)
include z

theorem literal (ib : i ∈ B) (y : Input I) :
    Serve D 1 (h+2) q (1/q) (fun P x => agrees P x {i} y) := by
  have t : ok D 1 (h+2) {i} := ⟨singleton_subset_iff.mpr (b.top.sub z.data ib),
    by simp,by simp⟩
  simpa only [weightP,card_singleton,pow_one] using Serve.atom (q := q) t y

theorem left (ib : i ∈ B) :
    Serve D 1 (h+2) q ((1/q)*leftCost b u i) (leftTest b i) := by
  unfold leftCost
  by_cases eq : rank f B o i = B.card
  · rw [if_pos eq,mul_one]
    exact (z.literal ib o).relax le_rfl fun _ _ t => agree_one.mpr t.1
  rw [if_neg eq]
  have small := lt_of_le_of_ne (rank_le f B o i) eq
  have pick := b.first i small
  obtain ⟨y,hit⟩ := pick.live
  have nz : ∃ y, coeff f B o (b.miss i) y ≠ false := ⟨y,by rw [hit];decide⟩
  have ext := Side.inside z.side z.rates.pos (b.top.sub z.data)
    (z.data.coefficient B o (b.miss i)) pick.low nz (pick.small.trans_lt small)
    (singleton_subset_iff.mpr ib) (by simp) o
  rw [weightP,card_singleton,pow_one] at ext
  exact ext.relax le_rfl fun _ _ t => ⟨agree_one.mpr t.1,t.2.resolve_left eq⟩

theorem right (ib : i ∈ B) :
    Serve D 1 (h+2) q ((1/q)*rightCost u (rank f B o i)) (rightTest b i) := by
  unfold rightCost
  by_cases eq : rank f B o i = 1
  case neg =>
    rw [if_neg eq,mul_zero]
    exact Serve.zero le_rfl fun _ _ t => eq t.2.1
  rw [if_pos eq]
  have coord := (b.first_bit eq).1
  have nz : ∃ y, coeff f B o {i} y ≠ true := ⟨o,by rw [b.norm i ib];decide⟩
  have low := b.top.coeff_low (singleton_subset_iff.mpr ib) o
  rw [card_singleton] at low
  have ext := Side.inside z.side z.rates.pos (b.top.sub z.data)
    (z.data.coefficient B o {i}) low nz (by have := b.big; omega)
    (singleton_subset_iff.mpr ib) (by simp) (turn i o)
  rw [weightP,card_singleton,pow_one] at ext
  apply ext.relax le_rfl
  intro P x t
  refine ⟨agree_turn.mpr t.1,?_⟩
  rw [← coord]
  exact t.2.2

theorem extra_bound (i : I) :
    b.w i * leftCost b u i + b.w i * rightCost u (rank f B o i) ≤ A := by
  unfold leftCost rightCost
  by_cases eq : rank f B o i = B.card
  · have ne : rank f B o i ≠ 1 := by have := b.big; omega
    rw [if_pos eq,if_neg ne,b.fair.full i eq,mul_one,mul_zero,add_zero]
    exact z.rates.lit
  rw [if_neg eq]
  have small := lt_of_le_of_ne (rank_le f B o i) eq
  have spec := b.first i small
  have s := spec.small.trans_lt small
  by_cases rankone : rank f B o i = 1
  · rw [if_pos rankone,(b.first_bit rankone).2]
    have le : b.len i ≤ 1 := spec.small.trans_eq rankone
    have eq1 : b.len i = 1 := by
      by_contra bad
      have e := spec.low
      rw [show b.len i = 0 by omega] at e
      obtain ⟨y,hit⟩ := spec.live
      have fl : coeff f B o (b.miss i) o = true := (e o y).trans hit
      rw [(b.first_bit rankone).1] at fl
      exact Bool.noConfusion ((b.norm i (spec.sub spec.mem)).symm.trans fl)
    rw [eq1]
    linarith only [z.rates.both]
  rw [if_neg rankone,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_right spec.cap (z.rates.nn _)).trans (z.rates.first _ s)

theorem line (ib : i ∈ B) :
    Supply D 1 (h+2) q ((1+A)*(1/q)) (fun P x => b.literal P x i) := by
  have l : Serve D 1 (h+2) q (1/q) (baseLeft o i) :=
    (z.literal ib o).relax le_rfl fun _ _ t => agree_one.mpr t
  have r : Serve D 1 (h+2) q (1/q) (baseRight o i) :=
    (z.literal ib (turn i o)).relax le_rfl fun _ _ t => agree_turn.mpr t
  have pay := ((Supply.scale l (show 0 ≤ 1-b.w i by linarith only [b.half i])).add
    (Supply.scale r (b.pos i))).add
      ((Supply.scale (z.left ib) (b.pos i)).add (Supply.scale (z.right ib) (b.pos i)))
  apply pay.relax
  · linarith only [mul_le_mul_of_nonneg_right (z.extra_bound i) (one_div_pos.mpr z.rates.pos).le]
  intro P x
  by_cases mem : i ∈ P
  · by_cases sign : x i = o i
    · simp only [Prices.literal,leftTest,rightTest,mark,baseLeft,baseRight,mem,sign,
        if_true,ne_eq,not_true_eq_false,true_and,false_and,if_false,mul_zero,zero_add,add_zero,
        mul_one]
      split <;> simp
    simp only [Prices.literal,leftTest,rightTest,mark,baseLeft,baseRight,mem,sign,
      if_true,ne_eq,not_false_eq_true,true_and,false_and,if_false,mul_zero,zero_add,add_zero,
      mul_one]
    split <;> simp
  simp [Prices.literal,leftTest,rightTest,mark,baseLeft,baseRight,mem]

end Budget

end Direct.Primes.Flow
