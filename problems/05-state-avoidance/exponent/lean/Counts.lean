import Std

namespace Avoidance

variable {S T : Type}

def count (D : List S) (f : S → Nat) : Nat := (D.map f).sum

theorem count_nil (f : S → Nat) : count [] f = 0 := rfl

theorem count_cons (x : S) (D : List S) (f : S → Nat) :
    count (x::D) f = f x + count D f := rfl

theorem count_add (D : List S) (f g : S → Nat) :
    count D (fun x => f x + g x) = count D f + count D g := by
  induction D with
  | nil => rfl
  | cons x xs ih => simp only [count_cons,ih]; omega

theorem count_mul (D : List S) (a : Nat) (f : S → Nat) :
    count D (fun x => a * f x) = a * count D f := by
  induction D with
  | nil => simp [count_nil]
  | cons x xs ih => simp only [count_cons,ih,Nat.mul_add]

theorem count_const (D : List S) (a : Nat) :
    count D (fun _ => a) = D.length * a := by
  induction D with
  | nil => simp [count_nil]
  | cons x xs ih => simp only [count_cons,ih,List.length_cons,Nat.succ_mul]; omega

theorem count_map (D : List S) (f : S → T) (g : T → Nat) :
    count (D.map f) g = count D (fun x => g (f x)) := by
  simp [count,Function.comp_def]

theorem count_perm {D E : List S} (h : D.Perm E) (f : S → Nat) :
    count D f = count E f := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [count_cons,count_cons,ih]
  | swap x y l => simp only [count_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem count_swap (D : List S) (E : List T) (f : S → T → Nat) :
    count D (fun x => count E (f x)) = count E (fun y => count D (fun x => f x y)) := by
  induction D with
  | nil => simp [count_nil,count_const]
  | cons x xs ih =>
    simp only [count_cons,ih]
    exact (count_add E (f x) (fun y => count xs (fun a => f a y))).symm

theorem count_le {D : List S} {f g : S → Nat} (h : ∀ x ∈ D, f x ≤ g x) :
    count D f ≤ count D g := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [count_cons,count_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem count_congr {D : List S} {f g : S → Nat} (h : ∀ x ∈ D, f x = g x) :
    count D f = count D g :=
  Nat.le_antisymm (count_le fun x e => Nat.le_of_eq (h x e))
    (count_le fun x e => Nat.le_of_eq (h x e).symm)

theorem count_tight {D : List S} {f g : S → Nat} (h : ∀ x ∈ D, f x ≤ g x)
    (eq : count D f = count D g) : ∀ x ∈ D, f x = g x := by
  induction D with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 : ∀ y ∈ xs, f y ≤ g y := fun y e => h y (by simp [e])
    have h3 := count_le h2
    rw [count_cons,count_cons] at eq
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    exact ih h2 (by omega) _ hy

theorem count_zero {D : List S} {f : S → Nat} :
    count D f = 0 ↔ ∀ x ∈ D, f x = 0 := by
  induction D with
  | nil => simp [count_nil]
  | cons x xs ih =>
    rw [count_cons, show f x + count xs f = 0 ↔ f x = 0 ∧ count xs f = 0 by omega, ih]
    simp

theorem count_append (D E : List S) (f : S → Nat) :
    count (D ++ E) f = count D f + count E f := by
  induction D with
  | nil => simp [count_nil]
  | cons x xs ih => simp only [List.cons_append,count_cons,ih,Nat.add_assoc]

def weighted (D P : List S) (b : Nat) := D ++ (List.replicate b P).flatten

theorem count_weighted (D P : List S) (b : Nat) (f : S → Nat) :
    count (weighted D P b) f = count D f + b * count P f := by
  unfold weighted
  rw [count_append]
  induction b with
  | zero => simp [count_nil]
  | succ b ih =>
    rw [List.replicate_succ,List.flatten_cons,count_append,Nat.succ_mul]
    omega

variable [DecidableEq S]

def test (x y : S) : Nat := if x = y then 1 else 0

theorem count_test (D : List S) (hd : D.Nodup) (x : S) :
    count D (fun y => test x y) = if x ∈ D then 1 else 0 := by
  induction D with
  | nil => simp [count_nil]
  | cons y ys ih =>
    have h := List.nodup_cons.mp hd
    rw [count_cons,ih h.2]
    by_cases e : x = y
    · subst x; simp [test,h.1]
    · simp [test,e]

theorem count_miss {D : List S} (f : S → S) (q : S) :
    count D (fun x => test (f x) q) = 0 ↔ ∀ x ∈ D, f x ≠ q := by
  rw [count_zero]
  simp [test]

end Avoidance
