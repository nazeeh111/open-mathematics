import Std

/-! Parity sums of finite sets. Pairing and extraction of a single term. -/
namespace Ribbon

noncomputable section
open Classical

def flag (P : Prop) : Bool := decide P
@[simp] theorem yes {P : Prop} : flag P=true ↔ P := by simp [flag]
@[simp] theorem no {P : Prop} : flag P=false ↔ ¬P := by simp [flag]
theorem eqflag {P Q : Prop} : flag P=flag Q ↔ (P ↔ Q) := by simp [flag]
theorem diffbit (a b : Bool) : (a ^^ b) = true ↔ a ≠ b := by cases a <;> cases b <;> decide
theorem eqbit (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
theorem xorbool (P Q : Prop) : (flag P ^^ flag Q) = flag (¬(P ↔ Q)) := by
  rw [Bool.eq_iff_iff,diffbit,yes,Ne,eqflag]
theorem flagand (P Q : Prop) : flag (P ∧ Q) = (flag P && flag Q) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,yes,yes,yes]
theorem flagnot (P : Prop) : flag (¬ P) = !flag P := by
  by_cases p : P
  · rw [yes.mpr p,no.mpr (not_not.mpr p)];rfl
  rw [no.mpr p,yes.mpr p];rfl
theorem quad (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => parity f k ^^ f k

variable {n m i j : Nat} {f g : Nat → Bool}

theorem parity.congr (e : ∀ i, i<n → f i=g i) : parity f n = parity g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,ih (fun i a => e i (by omega)),e _ (by omega)]

theorem parity.zero (h : ∀ i, i<n → f i=false) : parity f n=false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity,ih (fun i a => h i (by omega)),h _ (by omega)];rfl

theorem parity.single (l : i<n) (h : ∀ k, k<n → k≠i → f k=false) :
    parity f n=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [parity]
    by_cases b : n=i
    · subst n
      rw [parity.zero (fun k a => h k (by omega) (by omega)),Bool.false_xor]
    rw [ih (by omega) (fun k a => h k (by omega)),h _ (by omega) b,Bool.xor_false]

theorem parity.one (l : i<n) (h : ∀ k, k<n → (f k=true ↔ k=i)) :
    parity f n=true := by
  have q : ∀ k, k<n → k≠i → f k=false :=
    fun k t d => Bool.eq_false_iff.mpr (fun e => d ((h k t).mp e))
  exact (parity.single l q).trans ((h i l).mpr rfl)

theorem parity.find (h : parity f n=true) : ∃ i, i<n ∧ f i=true := by
  apply Classical.byContradiction
  intro p
  have t := parity.zero (n:=n) (f:=f) (fun k l => Bool.eq_false_iff.mpr (fun e => p ⟨k,l,e⟩))
  simp [t] at h

theorem parity.add (f g : Nat → Bool) (n : Nat) :
    parity (fun k => f k ^^ g k) n = (parity f n ^^ parity g n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [parity,ih,quad (parity f n) (parity g n) (f n) (g n)]

theorem parity.mul (a : Bool) (f : Nat → Bool) (n : Nat) :
    parity (fun k => a && f k) n = (a && parity f n) := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih => simp only [parity,ih,Bool.and_xor_distrib_left]

theorem parity.swap (a : Nat → Nat → Bool) (n m : Nat) :
    parity (fun i => parity (a i) m) n =
      parity (fun j => parity (fun i => a i j) n) m := by
  induction n with
  | zero =>
    symm
    exact parity.zero (by intros;rfl)
  | succ n ih =>
    rw [parity,ih]
    simp only [parity,parity.add]

theorem parity.row (a : Nat → Nat → Bool) (n m : Nat)
    (e : ∀ i, i<n → parity (a i) m=f i)
    (d : ∀ j, j<m → parity (fun i => a i j) n=g j) :
    parity f n=parity g m :=
  (parity.congr e).symm.trans ((parity.swap a n m).trans (parity.congr d))

theorem parity.pairs (P : Nat → Nat → Prop)
    (sy : ∀ i j, P i j → P j i)
    (ne : ∀ i j, P i j → i≠j)
    (un : ∀ i j k, P i j → P i k → j=k)
    (h : ∀ i, i<n → f i=true → ∃ j, j<n ∧ P i j ∧ f j=true) :
    parity f n=false := by
  let a := fun i j => flag (i<j ∧ P i j ∧ f i=true ∧ f j=true)
  suffices g : ∀ i, i<n → (parity (a i) n ^^ parity (fun k => a k i) n) = f i by
    have z := parity.congr (f:=fun i => parity (a i) n ^^ parity (fun k => a k i) n) g
    rw [← z,parity.add,parity.swap a n n,Bool.xor_self]
  intro i l
  rw [← parity.add]
  cases t : f i with
  | false =>
    apply parity.zero
    intro k _
    rw [eqbit]
    unfold a
    rw [eqflag]
    simp [t]
  | true =>
    obtain ⟨j,m,w,z⟩ := h i l t
    apply parity.one m
    intro k _
    rw [diffbit]
    constructor
    · intro d
      by_cases p : P i k
      · exact un _ _ _ p w
      apply False.elim
      apply d
      rw [eqflag]
      exact ⟨fun q => False.elim (p q.2.1),fun q => False.elim (p (sy k i q.2.1))⟩
    intro e
    subst k
    have := ne i j w
    have u := sy i j w
    unfold a
    rw [Ne,eqflag]
    simp only [w,u,t,z,true_and,and_true]
    omega

theorem minNat {P : Nat → Prop} (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k≤j := by
  obtain ⟨k,e⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases t : ∃ j, j<k ∧ P j
    · obtain ⟨j,l,b⟩ := t
      exact ih j l b
    exact ⟨k,e,fun j q => Nat.le_of_not_gt (fun l => t ⟨j,l,q⟩)⟩

theorem minBy {α : Sort _} {P : α → Prop} (f : α → Nat) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → f k≤f j := by
  obtain ⟨x,r⟩ := h
  obtain ⟨m,⟨a,b,c⟩,e⟩ := minNat (P:=fun i => ∃ k, P k ∧ f k=i) ⟨f x,x,r,rfl⟩
  rw [← c] at e
  exact ⟨a,b,fun j p => e _ ⟨j,p,rfl⟩⟩

theorem maxBy {P : Nat → Prop} (f : Nat → Nat) (bound : ∀ i, P i → f i≤n)
    (h : ∃ k, P k) : ∃ k, P k ∧ ∀ j, P j → f j≤f k := by
  obtain ⟨a,b,e⟩ := minBy (fun k => n-f k) h
  exact ⟨a,b,fun j p => by have := e j p;have := bound j p;have := bound a b;omega⟩

end

end Ribbon
