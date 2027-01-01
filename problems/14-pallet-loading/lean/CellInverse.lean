import CellCounts

/-!
An integer inverse of consecutive-sum convolution in the presence of
an unknown constant. The inverse multiplies the original entries by
the window length and leaves the additive constant unchanged.
-/
namespace PalletLoading.Cells.Section

open Finset

def orbit (m n : ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ i ∈ range m, f ((x+n*i)%m)

theorem orbit_flat (m n : ℕ) (cop : m.Coprime n) (f : ℕ → ℤ) :
    ∀ x, orbit m n f x = orbit m n f 0 := by
  have hm : Repeats m (orbit m n f) := by
    intro j
    unfold orbit
    apply sum_congr rfl
    intro i _
    rw [Nat.add_right_comm,Nat.add_mod_right]
  have hn : Repeats n (orbit m n f) := by
    intro j
    have h := sum_range_succ' (fun i => f ((j+n*i)%m)) m
    rw [sum_range_succ] at h
    have last : (j+n*m)%m = j%m := by rw [Nat.mul_comm n m,Nat.add_mul_mod_self_left]
    have step (i : ℕ) : j+n*(i+1) = j+n+n*i := by
      rw [Nat.mul_succ]
      omega
    simp only [last,step,Nat.mul_zero,Nat.add_zero] at h
    exact (add_right_cancel h).symm
  have one := hm.gcd hn
  rw [cop.gcd_eq_one] at one
  intro x
  induction x with
  | zero => rfl
  | succ x ih => exact (one x).trans ih

theorem orbit_identity (m n : ℕ) (cop : m.Coprime n) (f : ℕ → ℤ) (x : ℕ) :
    ∑ k ∈ range m, cycle m n f (x+n*k) = (n : ℤ) * orbit m n f x := by
  unfold cycle
  rw [sum_comm]
  have inner : ∀ i ∈ range n, ∑ k ∈ range m, f ((x+n*k+i)%m) = orbit m n f x := by
    intro i _
    rw [orbit_flat m n cop f x,← orbit_flat m n cop f (x+i)]
    unfold orbit
    apply sum_congr rfl
    intro k _
    rw [Nat.add_right_comm]
  rw [sum_congr rfl inner]
  simp [nsmul_eq_mul]

/-- Prefix differences along the length-n step. The input is a table
of m entries, queried only at indices strictly smaller than m. -/
def differences (m n : ℕ) (F : ℕ → ℤ) (x t : ℕ) :=
  ∑ k ∈ range t, (F ((x+n*k+1)%m) - F ((x+n*k)%m))

def recoverCycle (m n : ℕ) (F : ℕ → ℤ) (x : ℕ) : ℤ :=
  (∑ k ∈ range m, (F ((x+n*k)%m) - (n : ℤ) * differences m n F x k)) / (m : ℤ)

theorem cycle_index (m n : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    cycle m n f (x%m) = cycle m n f x := by
  unfold cycle
  apply sum_congr rfl
  intro k _
  rw [Nat.mod_add_mod]

theorem difference_exact {m n : ℕ} {f F : ℕ → ℤ} {offset : ℤ}
    (input : ∀ x, F (x%m) = cycle m n f x + offset) (x t : ℕ) :
    differences m n F x t = f ((x+n*t)%m) - f (x%m) := by
  induction t with
  | zero => simp [differences]
  | succ t ih =>
    unfold differences at ih ⊢
    rw [sum_range_succ,ih,input,input,Nat.mul_succ,←Nat.add_assoc]
    have h := cycle_step m n f (x+n*t)
    omega

theorem recover_exact {m n : ℕ} (pos : 0 < m) (cop : m.Coprime n)
    {f F : ℕ → ℤ} {offset : ℤ} (input : ∀ x, F (x%m) = cycle m n f x + offset) (x : ℕ) :
    recoverCycle m n F x = (n : ℤ) * f (x%m) + offset := by
  have eq : ∑ k ∈ range m, (F ((x+n*k)%m) - (n : ℤ) * differences m n F x k) =
      (m : ℤ) * ((n : ℤ) * f (x%m) + offset) := by
    simp only [input,difference_exact input,sum_sub_distrib,←mul_sum,sum_add_distrib,
      orbit_identity m n cop f x,sum_const,card_range,nsmul_eq_mul]
    unfold orbit
    ring
  unfold recoverCycle
  rw [eq]
  exact Int.mul_ediv_cancel_left _ (show (m : ℤ) ≠ 0 by omega)

end PalletLoading.Cells.Section
