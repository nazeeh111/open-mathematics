import StateAvoidance

/- Double counting at actual word cuts. Index zero is the shortest
   suffix, and successive suffixes are built by prepending blocks. -/
namespace Cascaded
open StateAvoidance

abbrev Word := List (Fin 2)

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_const (n k : Nat) : total n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.succ_mul]

theorem total_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i l => h i (by omega)) (h n (by omega))

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    omega

theorem total_swap (m n : Nat) (f : Nat → Nat → Nat) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => simp [total,total_const]
  | succ m ih => simp only [total,ih,total_add]

theorem total_window {f : Nat → Nat} {n x d v : Nat}
    (endpt : x+d ≤ n) (hit : ∀ i, x ≤ i → i < x+d → v ≤ f i) :
    d*v ≤ total n f := by
  have inside : d*v ≤ total (x+d) f := by
    clear endpt
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul,Nat.add_succ,total]
      exact Nat.add_le_add (ih fun i l r => hit i l (by omega)) (hit (x+d) (by omega) (by omega))
  apply Nat.le_trans inside
  clear hit inside
  induction n with
  | zero => rw [show x+d=0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases eq : x+d=n+1
    · rw [eq]; exact Nat.le_refl _
    rw [total]
    have := ih (by omega)
    omega

private theorem crossing {l : Nat → Nat} {g B h : Nat}
    (base : l 0 ≤ B) (step : ∀ i < h, l (i+1) ≤ l i+B)
    (tail : g ≤ l h) : ∃ i, i ≤ h ∧ g ≤ l i ∧ l i ≤ g+B := by
  induction h with
  | zero => exact ⟨0,Nat.le_refl _,tail,by omega⟩
  | succ h ih =>
    by_cases yes : g ≤ l h
    · obtain ⟨i,a,b,c⟩ := ih (fun i hi => step i (by omega)) yes
      exact ⟨i,by omega,b,c⟩
    have := step h (by omega)
    exact ⟨h+1,Nat.le_refl _,tail,by omega⟩

theorem spacing {l : Nat → Nat} {g B h d : Nat}
    (base : l 0 ≤ B) (step : ∀ i < h, l i ≤ l (i+1) ∧ l (i+1) ≤ l i+B)
    (tail : g+(d+1)*B ≤ l h) (bp : 0 < B) :
    ∃ x, x+d ≤ h ∧ ∀ i, x ≤ i → i < x+d → g ≤ l i ∧ l i ≤ g+(d+1)*B := by
  obtain ⟨x,xh,gl,lg⟩ := crossing base (fun i hi => (step i hi).2) (by omega : g ≤ l h)
  have grow (t : Nat) (ht : x+t ≤ h) :
      g ≤ l (x+t) ∧ l (x+t) ≤ g+(t+1)*B := by
    induction t with
    | zero => simpa using And.intro gl lg
    | succ t ih =>
      rw [Nat.add_succ, ← Nat.add_one (x+t)]
      have := step (x+t) (by omega)
      have := ih (by omega)
      rw [Nat.succ_mul (t+1)]
      omega
  have xb : x+d ≤ h := by
    apply Nat.le_of_not_gt
    intro bad
    have le := (grow (h-x) (by omega)).2
    rw [Nat.add_sub_of_le xh] at le
    have := Nat.mul_lt_mul_of_pos_right (show h-x+1<d+1 by omega) bp
    omega
  refine ⟨x,xb,?_⟩
  intro i il ir
  have a := grow (i-x) (by omega)
  rw [Nat.add_sub_of_le il] at a
  have := Nat.mul_le_mul_right B (show i-x+1≤d+1 by omega)
  omega

variable {S : Type} [DecidableEq S]

def count : List S → (S → Nat) → Nat
  | [], _ => 0
  | x::xs, f => f x + count xs f

def hit (x y : S) : Nat := if x=y then 1 else 0

def hits (δ : S → Fin 2 → S) (A : List S) (w : Word) (q : S) : Nat :=
  count A (fun x => hit (run δ x w) q)

private theorem one {x : Nat → S} {n : Nat}
    (inj : ∀ i < n, ∀ j < n, x i = x j → i=j) (y : S) :
    total n (fun j => hit y (x j)) ≤ 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    by_cases a : y=x n
    · have z : total n (fun j => hit y (x j)) ≤ total n (fun _ => 0) := by
        apply total_le
        intro i hi
        have ne : y≠x i := fun eq => by
          have := inj i (by omega) n (by omega) (eq.symm.trans a)
          omega
        simp [hit,ne]
      rw [total_const,Nat.mul_zero] at z
      rw [show hit y (x n) = 1 by simp [hit,a]]
      omega
    · have := ih fun i hi j hj => inj i (by omega) j (by omega)
      rw [show hit y (x n) = 0 by simp [hit,a]]
      omega

theorem hits_at_cut (δ : S → Fin 2 → S) (A : List S) (w z : Word)
    (q : S) {x : Nat → S} {n : Nat}
    (inj : ∀ i < n, ∀ j < n, x i = x j → i=j)
    (terminal : ∀ i < n, run δ (x i) z = q) :
    total n (fun j => hits δ A w (x j)) ≤ hits δ A (w++z) q := by
  unfold hits
  induction A with
  | nil => simp [count,total_const]
  | cons y A ih =>
    simp only [count,total_add]
    refine Nat.add_le_add ?_ ih
    by_cases e : run δ y (w++z) = q
    · rw [show hit (run δ y (w++z)) q=1 by simp [hit,e]]
      exact one inj _
    · have H : total n (fun j => hit (run δ y w) (x j)) ≤ total n (fun _ => 0) := by
        apply total_le
        intro j hj
        have ne : run δ y w ≠ x j := fun eq => e (by
          rw [show run δ y (w++z) = run δ (run δ y w) z from List.foldl_append]
          rw [eq,terminal j hj])
        simp [hit,ne]
      rw [total_const,Nat.mul_zero] at H
      exact Nat.le_trans H (Nat.zero_le _)

end Cascaded
