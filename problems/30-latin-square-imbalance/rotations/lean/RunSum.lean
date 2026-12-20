import Runs
import Mathlib.Algebra.BigOperators.Intervals

/-! Summing the two bounds for the number of cut crossings. -/

namespace Balance.Rotation
open Finset
variable {n : ℕ}

def cap (m : ℕ) : ℤ := 2*m-2*↑(m/2)
def tailCap (j : ℕ) : ℤ := cap (j+1) + (if j = 0 then 0 else 2)
def limit (n : ℕ) : ℤ := (n:ℤ)^2+6*n-15

lemma sum_cap (m : ℕ) :
    2*(∑ j ∈ range (m+1), cap j) = ((m:ℤ)+1)^2-1+(m%2:ℕ) := by
  induction m with
  | zero => simp [cap]
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih,cap]
    push_cast
    ring_nf
    omega

lemma sum_tail (h : ℕ) (hp : 0 < h) :
    2*(∑ j ∈ range h, tailCap j) ≤ ((h:ℤ)+1)^2 + 4*h-4 := by
  have he := sum_cap h
  rw [sum_range_succ'] at he
  have hz : cap 0 = 0 := by simp [cap]
  rw [hz,add_zero] at he
  have e (j : ℕ) : tailCap j = cap (j+1)+(2-(if j=0 then 2 else 0)) := by
    unfold tailCap; split <;> omega
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,sum_ite_eq',if_pos (mem_range.mpr hp),sum_const,
    card_range,nsmul_eq_mul,mul_add,he]
  have : (↑(h%2):ℤ) ≤ 1 := by omega
  linarith

lemma cap_upper (g : ℕ → ℤ) (b h : ℕ) (hh : 0 < h)
    (hl : ∀ l, l < b+1 → g l ≤ cap l)
    (hr : ∀ l, b+1 ≤ l → l < b+1+h → g l ≤ tailCap (b+1+h-1-l)) :
    2*(∑ l ∈ range (b+1+h), g l) ≤ ((b:ℤ)+1)^2 + ((h:ℤ)+1)^2 + 4*h-4 := by
  rw [sum_range_add,mul_add]
  have left : 2*(∑ l ∈ range (b+1), g l) ≤ ((b:ℤ)+1)^2 := by
    have e := sum_le_sum (s := range (b+1)) fun l hl' => hl l (mem_range.mp hl')
    have : (↑(b%2):ℤ) ≤ 1 := by omega
    linarith only [e,this,sum_cap b]
  have right : (∑ j ∈ range h, g (b+1+j)) ≤ ∑ j ∈ range h, tailCap j := by
    rw [← sum_range_reflect tailCap h]
    refine sum_le_sum fun j hj => ?_
    have e := hr (b+1+j) (by omega) (by have := mem_range.mp hj; omega)
    rwa [show b+1+h-1-(b+1+j) = h-1-j by omega] at e
  linarith only [left,right,sum_tail h hh]

theorem column_limit (f : Fin n → Fin n) (hf : Function.Bijective f)
    (T : Equiv.Perm (Fin n)) (hp : PathBounds f T) (hn : 7 ≤ n) :
    4*variation f T ≤ limit n := by
  let b := n/2+1
  let h := n-1-b
  have add : b+1+h=n := by unfold h b; omega
  have pos : 0 < h := by unfold h b; omega
  have hl (l : ℕ) (h0 : l < b+1) : crossings f T l ≤ cap l :=
    (run_estimate f hf T hp (l:=l) (by omega)).1
  have hr (l : ℕ) (h1 : b+1 ≤ l) (h0 : l < b+1+h) :
      crossings f T l ≤ tailCap (b+1+h-1-l) := by
    have e := (run_estimate f hf T hp (l:=l) (by omega)).2
    unfold tailCap cap
    split <;> omega
  have e := cap_upper _ b h pos hl hr
  rw [add, ← variation_cuts] at e
  have eb : 2*(b:ℤ) = n+1 ∨ 2*(b:ℤ) = n+2 := by unfold b; omega
  have eh : (b:ℤ)+1+h=n := by exact_mod_cast add
  unfold limit
  have erh : (h:ℤ) = (n:ℤ)-b-1 := by omega
  rw [erh] at e
  rcases eb with eb|eb
  · have z : 2*(b:ℤ)-(n:ℤ)-1 = 0 := by omega
    have eq := congrArg (fun j : ℤ => j^2) z
    dsimp only at eq
    linarith only [e,eq,z]
  · have en : (n:ℤ) = 2*((b:ℤ)-1) := by omega
    have up : variation f T ≤ ((b:ℤ)-1)^2 + 3*((b:ℤ)-1)-4 := by
      rw [en] at e
      have e' : 2*variation f T ≤ 2*(((b:ℤ)-1)^2 + 3*((b:ℤ)-1)-4)+1 := by
        linarith only [e]
      omega
    rw [en]
    linarith only [up]

lemma limit_strict (hn : n % 3 = 1) (h : 11 ≤ n) : limit n < 4*low n := by
  have pos : 0 ≤ ((n:ℤ)-11)*((n:ℤ)-3) := mul_nonneg (by omega) (by omega)
  unfold limit
  linarith only [pos,(low_arith hn).1]

end Balance.Rotation
