import Direct.SweepMass

/-! Sum the votes of all walks without listing those walks. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

open scoped BigOperators
variable {w b k : ℕ}

def score (a : Routes f w b) (C : Finset I) : ℕ → Finset I → ℕ
  | 0, _ => 0
  | t+1, P => ∑ i ∈ a.names P,
      (score a C t (a.dest P i) + (2*w+1)^t * entered C P (a.dest P i))

theorem score_bound [Fintype I] (a : Routes f w b) (p : Prime f P)
    (width : ∀ X ⊆ C, (active f C X).card ≤ w) (t : ℕ) :
    (2*w+1)^t * (t * (w+1)) ≤ (2*w+1) *
    (2 * score a C t P + (2*w+1)^t * (P ∩ C).card) := by
  let m := 2*w+1
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    let D := a.names P
    let u i := (a.dest P i ∩ C).card
    let v i := entered C P (a.dest P i)
    let s i := score a C t (a.dest P i)
    have each (i) (z : i ∈ D) :
        m^t * (t * (w+1)) ≤ m * (2*s i + m^t * u i) :=
      ih (a.valid _ p _ z).1
    have all := Finset.sum_le_sum each
    have size : D.card = m := a.degree _ p
    rw [const_sum, size, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at all
    have old := Nat.le_of_mul_le_mul_left all (by unfold m; omega : 0 < m)
    have g : (w+1) + ∑ i ∈ D, u i ≤ 2 * (∑ i ∈ D, v i) + m * (P ∩ C).card :=
      local_gain a p width
    have now := Nat.mul_le_mul_left (m^t) g
    rw [Nat.mul_add (m^t) (w+1), Nat.mul_add (m^t) (2 * ∑ i ∈ D, v i),
      Nat.mul_left_comm (m^t) 2, ← Nat.mul_assoc (m^t) m, ← pow_succ] at now
    have pair := Nat.add_le_add old now
    have finish : m^t * (t * (w+1)) + m^t * (w+1) ≤
        2 * ((∑ i ∈ D, s i) + m^t * ∑ i ∈ D, v i) + m^(t+1) * (P ∩ C).card := by
      rw [Nat.mul_add 2]
      omega
    have rec : score a C (t+1) P = (∑ i ∈ D, s i) + m^t * ∑ i ∈ D, v i := by
      rw [score, sum_add_distrib, ← mul_sum]
    rw [rec]
    have result := Nat.mul_le_mul_left m finish
    rw [← Nat.mul_add (m^t), ← Nat.succ_mul, ← Nat.mul_assoc m, Nat.mul_comm m (m^t),
      ← pow_succ] at result
    exact result

theorem control_votes [Fintype I] (a : Routes f w b) (p : Prime f P)
    (width : ∀ X ⊆ C, (active f C X).card ≤ w) (budget : C.card ≤ k) :
    (2*w+1)^(4*k) * k ≤ 2 * score a C (4*k) P := by
  let m := 2*w+1
  have h := score_bound a p width (4*k)
  have n : (P ∩ C).card ≤ k := (card_le_card inter_subset_right).trans budget
  have e : m * k + m * (P ∩ C).card ≤ 4*k*(w+1) := by
    have y := Nat.mul_le_mul_left m n
    have t : 4*k*(w+1) = k*4*w + k*4 := by rw [Nat.mul_succ, Nat.mul_comm 4 k]
    rw [t, Nat.mul_comm k 4, Nat.mul_assoc, Nat.mul_comm k w]
    have v : m*k = 2*(w*k)+k := by unfold m; rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega
  have lower := (Nat.mul_le_mul_left (m^(4*k)) e).trans h
  rw [Nat.mul_add (m^(4*k)), Nat.mul_left_comm (m^(4*k)) m,
    Nat.mul_left_comm (m^(4*k)) m, Nat.mul_add m (2 * score a C (4*k) P)] at lower
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right lower) (by unfold m; omega)

end Direct.Sweep
