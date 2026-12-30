import Direct.SweepMoves
import Direct.SweepBalance

/-! At a prime with many distinct added names, at least half the choices change the controls. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

open scoped BigOperators

variable {w b : ℕ}

/-- Only the observable conditions are needed. The choice of successors
may be different at every prime. The learner truncates to 2w+1 names. -/
structure Routes (f : Finset I → Prop) (w b : ℕ) where
  names : Finset I → Finset I
  dest : Finset I → I → Finset I
  degree : ∀ P, Prime f P → (names P).card = 2*w+1
  valid : ∀ P, Prime f P → ∀ i ∈ names P,
    Prime f (dest P i) ∧ i ∈ dest P i \ P ∧ (dest P i \ P).card ≤ b

theorem make_routes [Fintype I] (large : ∀ P, Prime f P → 2*w < (moves f P b).card) :
    Nonempty (Routes f w b) := by
  have names (P : Finset I) : ∃ T : Finset I, Prime f P →
      T ⊆ moves f P b ∧ T.card = 2*w+1 := by
    by_cases p : Prime f P
    · obtain ⟨T,m,s⟩ := exists_subset_card_eq (large P p)
      exact ⟨T,fun _ => ⟨m,s⟩⟩
    · exact ⟨∅,fun a => (p a).elim⟩
  let Y (P) := (names P).choose
  have pick (P : Finset I) (i : I) : ∃ Q : Finset I, Prime f P → i ∈ Y P →
      Prime f Q ∧ i ∈ Q \ P ∧ (Q \ P).card ≤ b := by
    by_cases e : Prime f P ∧ i ∈ Y P
    · obtain ⟨Q,q⟩ := (mem_filter.mp (((names P).choose_spec e.1).1 e.2)).2
      exact ⟨Q,fun _ _ => q⟩
    · exact ⟨∅, fun x y => (e ⟨x,y⟩).elim⟩
  exact ⟨⟨Y,fun P i => (pick P i).choose,fun P p => ((names P).choose_spec p).2,
    fun P p i m => (pick P i).choose_spec p m⟩⟩

def entered (C P Q : Finset I) := ((Q ∩ C) \ (P ∩ C)).card

theorem drift (P Q C : Finset I) :
    (if P ∩ C = Q ∩ C then 0 else 1) + (Q ∩ C).card ≤
    2 * entered C P Q + (P ∩ C).card := by
  by_cases h : P ∩ C = Q ∩ C
  · rw [if_pos h,h]
    omega
  rw [if_neg h]
  have x := card_sdiff_add_card_inter (Q ∩ C) (P ∩ C)
  have y := card_sdiff_add_card_inter (P ∩ C) (Q ∩ C)
  rw [inter_comm (P ∩ C)] at y
  unfold entered
  have d : (Q ∩ C) \ (P ∩ C) ≠ ∅ ∨ (P ∩ C) \ (Q ∩ C) ≠ ∅ := by
    by_contra n
    push_neg at n
    exact h (Subset.antisymm (sdiff_eq_empty_iff_subset.mp n.2) (sdiff_eq_empty_iff_subset.mp n.1))
  rcases d with d|d
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr d)
    omega
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr d)
    omega

theorem const_sum {J : Type} (s : Finset J) (a : ℕ) : ∑ _ ∈ s, a = s.card * a := by
  rw [sum_const]
  have nsmul (n : ℕ) : n • a = n * a := by
    induction n with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, Nat.succ_mul]
  exact nsmul _

theorem local_gain [Fintype I] (a : Routes f w b) (p : Prime f P)
    (width : ∀ X ⊆ C, (active f C X).card ≤ w) :
    w+1 + ∑ i ∈ a.names P, (a.dest P i ∩ C).card ≤
    2 * ∑ i ∈ a.names P, entered C P (a.dest P i) + (2*w+1) * (P ∩ C).card := by
  let same i := P ∩ C = a.dest P i ∩ C
  have sub : ((a.names P).filter same) ⊆ active f C (P ∩ C) := by
    intro i z
    obtain ⟨m,e⟩ := mem_filter.mp z
    have v := a.valid P p i m
    exact mem_filter.mpr ⟨mem_univ _,unchanged v.1 v.2.1 e⟩
  have cap := (card_le_card sub).trans (width _ inter_subset_right)
  have num := filter_card_add_filter_neg_card_eq_card (s := a.names P) same
  rw [a.degree P p] at num
  have many : w + 1 ≤ ((a.names P).filter fun i => ¬same i).card := by omega
  have all := Finset.sum_le_sum (s := a.names P) (fun i _ => drift P (a.dest P i) C)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, const_sum, a.degree P p] at all
  have cnt : (∑ i ∈ a.names P, if P ∩ C = a.dest P i ∩ C then 0 else 1) =
      ((a.names P).filter fun i => ¬same i).card := by
    have eq (i : I) : (if P ∩ C = a.dest P i ∩ C then (0:ℕ) else 1) =
        (if ¬same i then 1 else 0) := by
      by_cases h : P ∩ C = a.dest P i ∩ C <;> simp [same,h]
    simp_rw [eq]
    rw [← sum_filter, const_sum, Nat.mul_one]
  rw [cnt] at all
  exact (Nat.add_le_add_right many _).trans all

end Direct.Sweep
