import Prophet58.BoundaryGeomBound
import Mathlib.Data.Nat.Choose.Sum

/-! Writing the exhaustion recursion as a binomial probability.
The sum counts fewer than b rejections in j+b-1 decisions. -/
namespace Prophet58.Geom
noncomputable section
open Finset Gate
set_option maxHeartbeats 700000

def short (q : ℝ) (n b : ℕ) :=
  ∑ i ∈ range b, (1-q)^i*q^(n-i)*(n.choose i:ℝ)

private theorem total (q : ℝ) (n : ℕ) : short q n (n+1) = 1 := by
  rw [short,← add_pow,sub_add_cancel,one_pow]

private theorem advance (q : ℝ) {n b : ℕ} (hb : b ≤ n) :
    short q (n+1) (b+1) = mix q (short q n (b+1)) (short q n b) := by
  unfold short mix
  rw [sum_range_succ',sum_range_succ',mul_add,mul_sum,mul_sum,add_right_comm,
    ← sum_add_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl (fun i hi => ?_)
    have h := mem_range.mp hi
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,
      pow_succ (1-q) i,show n-i=n-(i+1)+1 by omega,pow_succ q (n-(i+1))]
    ring
  · simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,pow_zero,pow_succ]
    ring

theorem overrun_formula (q : ℝ) (j b : ℕ) (h : 0 < j+b) :
    overrun q j b = short q (j+b-1) b := by
  induction j generalizing b with
  | zero =>
    obtain ⟨i,rfl⟩ : ∃ i, b=i+1 := ⟨b-1,by omega⟩
    rw [overrun,zero_add,Nat.add_sub_cancel,total]
  | succ j ih =>
    induction b with
    | zero => simp only [overrun,short,range_zero,sum_empty]
    | succ b ir =>
      rw [overrun,ih (b+1) (by omega),ir (by omega),
        show j+1+(b+1)-1=j+b+1 by omega,show j+(b+1)-1=j+b by omega,
        show j+1+b-1=j+b by omega,advance q (Nat.le_add_left b j)]

theorem finite (j m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    root m q-radius m q-((m:ℝ)+2)*short q (j+m+1) (m+2) ≤ sSup (attainable j m q) ∧
    sSup (attainable j m q) ≤ root m q+radius m q := by
  have a := bound hq hu j m
  rw [overrun_formula q j (m+2) (by omega),show j+(m+2)-1=j+m+1 by omega] at a
  exact a

end
end Prophet58.Geom
