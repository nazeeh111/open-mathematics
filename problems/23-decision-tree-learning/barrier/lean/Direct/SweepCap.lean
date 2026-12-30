import Direct.SweepWalk

/-! A vote is cast once for each added name. The totals can be accumulated by position. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

open scoped BigOperators
variable {w b : ℕ}

theorem entered_sum (P Q C : Finset I) :
    entered C P Q = ∑ i ∈ C, entered {i} P Q := by
  have e (i : I) : entered {i} P Q = if i ∈ Q \ P then 1 else 0 := by
    by_cases x : i ∈ P <;> by_cases y : i ∈ Q <;>
      simp [entered,x,y,inter_singleton_of_mem,inter_singleton_of_not_mem]
  have z : ((Q ∩ C) \ (P ∩ C)) = C.filter fun i => i ∈ Q \ P := by
    ext
    simp
    tauto
  simp_rw [e]
  rw [← sum_filter, const_sum, Nat.mul_one, entered, z]

theorem score_sum (a : Routes f w b) (t : ℕ) (P C : Finset I) :
    score a C t P = ∑ i ∈ C, score a {i} t P := by
  induction t generalizing P with
  | zero => simp [score]
  | succ t ih =>
    rw [score]
    calc
      _ = ∑ i ∈ a.names P, ∑ j ∈ C, (score a {j} t (a.dest P i) +
          (2*w+1)^t * entered {j} P (a.dest P i)) := by
        apply sum_congr rfl
        intro i _
        rw [sum_add_distrib, ← mul_sum, ← entered_sum, ← ih]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [score]

theorem score_max (a : Routes f w b) (p : Prime f P) (C : Finset I) (t : ℕ) :
    score a C t P ≤ (2*w+1)^t * (t*b) := by
  induction t generalizing P with
  | zero => simp [score]
  | succ t ih =>
    rw [score]
    have side (i) (x : i ∈ a.names P) : entered C P (a.dest P i) ≤ b := by
      apply le_trans _ (a.valid _ p _ x).2.2
      apply card_le_card
      intro j z
      obtain ⟨h,e⟩ := mem_sdiff.mp z
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨h₁,fun q => e (mem_inter.mpr ⟨q,h₂⟩)⟩
    have z := Finset.sum_le_sum (s := a.names P) fun i x =>
      Nat.add_le_add (ih (a.valid _ p i x).1) (Nat.mul_le_mul_left ((2*w+1)^t) (side i x))
    rw [const_sum, a.degree _ p, ← Nat.mul_add, ← Nat.succ_mul, ← Nat.mul_assoc,
      ← pow_succ'] at z
    exact z

theorem total_votes [Fintype I] (a : Routes f w b) (p : Prime f P)
    (width : ∀ X ⊆ C, (active f C X).card ≤ w) {k : ℕ} (budget : C.card ≤ k) :
    ((2*w+1)^(4*k) * k ≤ 2 * ∑ i ∈ C, score a {i} (4*k) P) ∧
    ((∑ i : I, score a {i} (4*k) P) ≤ (2*w+1)^(4*k) * (4*k*b)) := by
  rw [← score_sum, ← score_sum]
  exact ⟨control_votes a p width budget, score_max a p _ _⟩

end Direct.Sweep
