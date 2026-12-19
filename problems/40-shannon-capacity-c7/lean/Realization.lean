import Marked
import Alignment

/-!
Finite length for the scheduled construction. A partial word has d
five-letter groups and each hole is one whole group. If its code has
weight W at a/b in group units, we prove the recurrence bound
    f n ≥ (a/b)^(n-d) W^m      whenever n ≥ m*d
as an integer inequality, including the initial segment n < d.

The final theorem connects the abstract delayed comparison with a
list of partial words and the exact floor-plus-one population.
-/
namespace C7.Realization
open Seven Seven.Template
set_option maxHeartbeats 3500000

variable {s : Rows} {f : Nat → Nat} {d n a b u v : Nat}

private theorem propagate (same : ∀ x ∈ s, x.length = d)
    (h : ∀ x ∈ s, u * a^(n + free x) ≤ v * f (n + free x) * b^(n + free x)) :
    u * a^n * score a b s ≤ v * total s n f * b^(d+n) := by
  induction s with
  | nil => simp [score,total]
  | cons x xs ih =>
    have z := h x (List.mem_cons_self ..)
    have others := ih (fun y hy => same y (List.mem_cons_of_mem x hy))
      (fun y hy => h y (List.mem_cons_of_mem x hy))
    have len := same x (List.mem_cons_self ..)
    have limit := free_le x
    have add : n + free x + (x.length - free x) = d+n := by omega
    change u*a^n*(price a b x + score a b xs) ≤ v*(f (n+free x) + total xs n f)*b^(d+n)
    rw [Nat.mul_add, Nat.mul_add v, Nat.add_mul]
    apply Nat.add_le_add _ others
    calc
      _ = u*a^(n+free x)*b^(x.length-free x) := by
        rw [price,Nat.pow_add]
        ac_rfl
      _ ≤ v*f (n+free x)*b^(n+free x)*b^(x.length-free x) :=
        Nat.mul_le_mul_right _ z
      _ = _ := by rw [Nat.mul_assoc (v*f _),← Nat.pow_add,add]

theorem stages (ok : good d s) (short : ∀ x ∈ s, free x < d)
    (start : ∀ i, i < d → f i = 1) (step : ∀ i, f (d+i) = total s i f)
    (order : b ≤ a) (gain : a^d ≤ score a b s)
    (m n : Nat) (enough : m*d ≤ n) :
    b^d * (score a b s)^m * a^n ≤ (a^d)^(m+1) * f n * b^n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.pow_one]
    clear enough
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases lt : n < d
      · rw [start n lt,Nat.mul_one]
        have shift := Nat.add_sub_of_le (Nat.le_of_lt lt)
        calc
          _ = b^(d-n) * (a^n*b^n) := by
            rw [← Nat.mul_assoc,Nat.mul_right_comm,← Nat.pow_add]
            rw [Nat.add_comm (d-n),shift,Nat.mul_comm]
          _ ≤ a^(d-n) * (a^n*b^n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left order _)
          _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (d-n),shift]
      obtain ⟨i,rfl⟩ : ∃ i, n = d+i := ⟨n-d,by omega⟩
      rw [step,Nat.pow_add a]
      apply Nat.le_trans _ (propagate ok.1 (n := i) (f := f) (b := b) (a := a) (v := a^d) (u := b^d)
        (fun x hx => ih (i+free x) (by have := short x hx; omega)))
      rw [Nat.mul_comm (a^d),← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ gain
  | succ m ih =>
    rw [Nat.succ_mul] at enough
    obtain ⟨i,rfl⟩ : ∃ i, n = d+i := ⟨n-d,by omega⟩
    have h := propagate ok.1 (n := i) (a := a) (b := b)
      (v := (a^d)^(m+1)) (u := b^d * (score a b s)^m) (f := f)
      (fun x _ => ih (i+free x) (by omega))
    rw [step,Nat.pow_succ (score a b s),Nat.pow_add a d i,Nat.pow_succ (a^d) (m+1)]
    calc
      _ = a^d * (b^d * score a b s ^ m * a^i * score a b s) := by ac_rfl
      _ ≤ a^d * ((a^d)^(m+1) * total s i f * b^(d+i)) := Nat.mul_le_mul_left _ h
      _ = _ := by ac_rfl

theorem finite_code {c m : Nat} (ok : good d s) (short : ∀ x ∈ s, free x < d)
    (rate : Marked.base ≤ c)
    (gain : (c^5)^d ≤ score (c^5) (Marked.base^5) s)
    (budget : ((c^5)^d)^(m+1) < (Marked.base^5)^d * (score (c^5) (Marked.base^5) s)^m) :
    Code (Marked.smallest c (5*(m*d))) (5*(m*d)) := by
  let X : Book := [[0]]
  have hx : Valid 1 X := by simp [Valid,X]
  let f := population s d 1 short
  have start : ∀ i, i < d → f i = 1^i := fun _ hi => population_base hi
  have step : ∀ i, f (d+i) = total s i f := population_step
  obtain ⟨W,gW,nW⟩ := construct hx rfl ok short start step (m*d)
  apply Marked.restrict (fromDistance (encoder gW nW))
  have cp : 0 < c^5 :=
    Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < Marked.base) rate)
  have h := stages ok short (by simpa using start) step (Nat.pow_le_pow_left rate 5)
    gain m (m*d) (Nat.le_refl _)
  unfold Above
  rw [Nat.pow_mul c, Nat.pow_mul Marked.base]
  apply Nat.lt_of_mul_lt_mul_left (a:=((c^5)^d)^(m+1))
  rw [← Nat.mul_assoc _ (f _)]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right budget (Nat.pow_pos cp)) h

variable {A N C R L I O : Type}

theorem scheduled_code {c m : Nat} (T : Delay.Tree A N C R L I O)
    (members : List A) (unique : members.Nodup) (encode : A → Row)
    (size : ∀ x ∈ members, (encode x).length = d)
    (short : ∀ x ∈ members, free (encode x) < d)
    (schedule : T.Schedule) (localRules : T.Local (fun x y => apart (encode x) (encode y)))
    (fixed : ∀ x y, T.input x T.root = T.input y T.root)
    (complete : ∀ x y, T.output x T.root = T.output y T.root → x = y)
    (rate : Marked.base ≤ c)
    (gain : (c^5)^d ≤ score (c^5) (Marked.base^5) (members.map encode))
    (budget : ((c^5)^d)^(m+1) <
      (Marked.base^5)^d * (score (c^5) (Marked.base^5) (members.map encode))^m) :
    Code (Marked.smallest c (5*(m*d))) (5*(m*d)) := by
  apply finite_code _ _ rate gain budget
  · constructor
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      exact size x hx
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {x y} h => Delay.Tree.separated schedule localRules
        fixed complete x y h) unique
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact short x hx

#print axioms C7.Realization.stages
#print axioms C7.Realization.finite_code
#print axioms C7.Realization.scheduled_code
end C7.Realization
