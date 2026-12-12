import Std

/-!
A sum-of-squares calculus for integer matrices. The last constructor
permits clearing a common positive denominator. Only the sign of the
sum of the entries and closure under entrywise products will be used.
-/
namespace C7

def total : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun i => f i.succ)

theorem total_add (n : Nat) (f g : Fin n → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total, total, ih]
    omega

theorem total_sub (n : Nat) (f g : Fin n → Int) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total, total, ih]
    omega

theorem total_left (n : Nat) (c : Int) (f : Fin n → Int) :
    total n (fun i => c * f i) = c * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Int.mul_add]

theorem total_right (n : Nat) (c : Int) (f : Fin n → Int) :
    total n (fun i => f i * c) = total n f * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Int.add_mul]

theorem total_const (n : Nat) (c : Int) : total n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem total_diag (n : Nat) (i : Fin n) (c : Int) :
    total n (fun j => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have ne (j : Fin n) : j.succ ≠ 0 := by
      intro h
      exact Nat.succ_ne_zero _ (congrArg Fin.val h)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [total, fun k => Ne.symm (ne k), total_const]
    · simp [total, ne, ih]

inductive Positive {ι : Type} : (ι → ι → Int) → Prop where
  | rank (v : ι → Int) : Positive (fun i j => v i * v j)
  | add {f g : ι → ι → Int} (pf : Positive f) (pg : Positive g) :
      Positive (fun i j => f i j + g i j)
  | scale (c : Int) (hc : 0 ≤ c) {f : ι → ι → Int} (pf : Positive f) :
      Positive (fun i j => c * f i j)
  | clear (c : Int) (hc : 0 < c) {f : ι → ι → Int}
      (pf : Positive (fun i j => c * f i j)) : Positive f

namespace Positive
variable {ι κ : Type} {f g : ι → ι → Int}

theorem restrict (h : Positive f) (u : κ → ι) :
    Positive (fun i j => f (u i) (u j)) := by
  induction h with
  | rank v => exact rank (fun i => v (u i))
  | add _ _ a b => exact add a b
  | scale c hc _ a => exact scale c hc a
  | clear c hc _ a => exact clear c hc a

theorem constant (c : Int) (hc : 0 ≤ c) :
    Positive (fun _ _ : ι => c) := by
  simpa using scale c hc (rank (fun _ : ι => 1))

theorem rank_mul (v : ι → Int) (h : Positive f) :
    Positive (fun i j => v i * v j * f i j) := by
  induction h with
  | rank w =>
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using
      rank (fun i => v i * w i)
  | add _ _ a b =>
    simp only [Int.mul_add]
    exact add a b
  | scale c hc _ a =>
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using scale c hc a
  | clear c hc _ a =>
    apply clear c hc
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using a

theorem product (p : Positive f) (q : Positive g) :
    Positive (fun i j => f i j * g i j) := by
  induction p with
  | rank v => exact rank_mul v q
  | add _ _ a b =>
    simp only [Int.add_mul]
    exact add a b
  | scale c hc _ a =>
    simp only [Int.mul_assoc]
    exact scale c hc a
  | clear c hc _ a =>
    apply clear c hc
    simpa only [Int.mul_assoc] using a

theorem matrix_sum {n : Nat} {a : Fin n → Fin n → Int} (p : Positive a) :
    0 ≤ total n (fun i => total n (a i)) := by
  induction p with
  | rank v =>
    simp only [total_left,total_right]
    by_cases h : 0 ≤ total n v
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -total n v := by omega
      have flip (x : Int) : x*x = (-x)*(-x) := by grind
      rw [flip]
      exact Int.mul_nonneg h' h'
  | add _ _ h k =>
    simp only [total_add]
    exact Int.add_nonneg h k
  | scale c hc _ h =>
    simp only [total_left]
    exact Int.mul_nonneg hc h
  | @clear c hc f _ h =>
    simp only [total_left] at h
    by_cases b : 0 ≤ total n (fun i => total n (f i))
    · exact b
    · have t := Int.mul_neg_of_pos_of_neg hc (Int.not_le.mp b)
      omega

end Positive
end C7
