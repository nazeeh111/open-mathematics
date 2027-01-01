import CellContacts
import CellTables

/-!
Sum signed cell counts using a product of one-dimensional weights.
For a rectangle this gives the product of two interval sums.
Projecting a tile onto a residue class is then a cyclic window sum.
-/
namespace PalletLoading.Cells.Section
open Finset

def intervalSum (f : ℕ → ℤ) (p d : ℕ) : ℤ :=
  ∑ k ∈ range d, f (p+k)

def score (W H : ℕ) (f g : ℕ → ℤ) (T : Board) : ℤ :=
  ∑ i ∈ range W, ∑ j ∈ range H, f i * g j * T i j

def indicator (m r i : ℕ) : ℤ := if i % m = r % m then 1 else 0

/-- The residue of the last point of the test interval. The first
point is x. Reversal uses width d and needs no modular inverse. -/
def lastResidue (m d x : ℕ) := indicator m (x + (d-1))

def projected (m r i : ℕ) : ℤ := if r % m = i then 1 else 0

variable {W H p q u v m n i j : ℕ} {f g : ℕ → ℤ}

theorem score_congr {T U : Board} (h : Agree W H T U) (f g : ℕ → ℤ) :
    score W H f g T = score W H f g U := by
  unfold score
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [h i (mem_range.mp hi) j (mem_range.mp hj)]

theorem score_add (W H : ℕ) (f g : ℕ → ℤ) (T U : Board) :
    score W H f g (fun i j => T i j + U i j) =
      score W H f g T + score W H f g U := by
  simp only [score,mul_add,sum_add_distrib]

theorem score_total {α : Type*} (W H : ℕ) (f g : ℕ → ℤ)
    (s : List α) (T : α → Board) :
    score W H f g (fun i j => total s (fun t => T t i j)) =
      total s (fun t => score W H f g (T t)) := by
  induction s with
  | nil => simp [score]
  | cons t s ih => simp only [total_cons,score_add,ih]

theorem dot_strip (h : p+u ≤ W) (f : ℕ → ℤ) :
    ∑ i ∈ range W, f i * inStrip p u i = intervalSum f p u := by
  have pre : ∑ i ∈ range p, f i * inStrip p u i = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [inStrip,if_neg (by omega),mul_zero]
  have post :
      ∑ i ∈ range (W-(p+u)), f (p+u+i) * inStrip p u (p+u+i) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [inStrip,if_neg (by omega),mul_zero]
  conv_lhs => rw [←Nat.add_sub_of_le h]
  rw [sum_range_add,post,add_zero,sum_range_add,pre,zero_add]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [inStrip,if_pos (by omega),mul_one]

theorem score_product (hp : p+u ≤ W) (hq : q+v ≤ H) (f g : ℕ → ℤ) :
    score W H f g (rect p q u v) = intervalSum f p u * intervalSum g q v := by
  rw [← dot_strip hp,← dot_strip hq]
  unfold score rect
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem score_swap (W H : ℕ) (f g : ℕ → ℤ) (F : Board) :
    score W H f g (fun i j => F j i) = score H W g f F := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (f j)]

theorem interval_same (m d x : ℕ) (same : p % m = q % m) :
    intervalSum (indicator m x) p d = intervalSum (indicator m x) q d := by
  unfold intervalSum
  apply sum_congr rfl
  intro k _
  have congruent : (p+k) % m = (q+k) % m := Nat.ModEq.add_right k same
  simp only [indicator,congruent]

theorem interval_full (m x p : ℕ) (pos : 0 < m) :
    intervalSum (indicator m x) p m = 1 := by
  induction p with
  | zero =>
    unfold intervalSum
    have e : ∀ i ∈ range m, indicator m x (0+i) = if i = x%m then 1 else 0 := by
      intro i hi
      simp only [indicator,zero_add,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [sum_congr rfl e,sum_ite_eq',if_pos (mem_range.mpr (Nat.mod_lt x pos))]
  | succ p ih =>
    have sw : intervalSum (indicator m x) (p+1) m + indicator m x p =
        intervalSum (indicator m x) p m + indicator m x (p+m) := by
      unfold intervalSum
      have h := sum_range_succ' (fun i => indicator m x (p+i)) m
      rw [sum_range_succ] at h
      simp only [Nat.add_zero] at h
      rw [h]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show p+1+i = p+(i+1) by omega]
    have same : indicator m x (p+m) = indicator m x p := by simp [indicator]
    rw [same,ih] at sw
    exact add_right_cancel sw

theorem interval_cycle (m d p x : ℕ) :
    intervalSum (lastResidue m d x) p d = cycle m d (projected m p) x := by
  induction d generalizing x with
  | zero => simp [intervalSum,cycle]
  | succ n ih =>
    have tail : ∑ i ∈ range n, lastResidue m (n+1) x (p+i) =
        cycle m n (projected m p) (x+1) := by
      cases n with
      | zero => simp [cycle]
      | succ d =>
        rw [←ih]
        unfold intervalSum
        have e : x+(d+1+1-1) = x+1+(d+1-1) := by omega
        simp only [lastResidue,e]
    have last : lastResidue m (n+1) x (p+n) = projected m p (x%m) := by
      have h : (p+n)%m = (x+n)%m ↔ p%m = x%m :=
        ⟨Nat.ModEq.add_right_cancel (Nat.ModEq.refl n),Nat.ModEq.add_right n⟩
      simp [lastResidue,indicator,projected,h]
    rw [intervalSum,sum_range_succ,tail,last,cycle_step]
    rw [cycle,cycle,sum_range_succ]

end PalletLoading.Cells.Section
