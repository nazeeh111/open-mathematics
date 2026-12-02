import Std
namespace Adam.PivotCut

variable {V : Type}

def row (f : V → Nat) (xs : List V) := (xs.map f).sum
def cut (P : V → V → Nat) (xs ys : List V) := row (fun i => row (P i) ys) xs

private theorem row_add (f g : V → Nat) (xs : List V) :
    row (fun i => f i + g i) xs = row f xs + row g xs := by
  induction xs with
  | nil => rfl
  | cons i t ih => simp [row] at *; omega

private theorem row_eq (f g : V → Nat) (xs : List V)
    (h : ∀ i ∈ xs, f i = g i) : row f xs = row g xs := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem row_const (b : Nat) (xs : List V) :
    row (fun _ => b) xs = xs.length * b := by
  induction xs with
  | nil => simp [row]
  | cons a t ih => simp [row, Nat.succ_mul] at *; omega

private theorem cut_swap (P : V → V → Nat) (x y : List V) :
    cut (fun i j => P j i) x y = cut P y x := by
  induction x with
  | nil =>
    change 0 = row (fun _ => 0) y
    simp [row_const]
  | cons a t ih =>
    change row (fun j => P j a) y + cut (fun i j => P j i) t y =
      row (fun i => P i a + row (P i) t) y
    rw [row_add, ih]; rfl

theorem product_formula (P : V → V → Nat) (x y : List V) (b : Nat)
    (balance : ∀ i ∈ x, row (P i) x + row (P i) y =
      row (fun j => P j i) x + row (fun j => P j i) y)
    (pair : ∀ i ∈ x, ∀ j ∈ y, P i j + P j i = b) :
    cut P x y + cut P x y = x.length * (y.length * b) := by
  have summed := row_eq _ _ x balance
  rw [row_add, row_add] at summed
  change cut P x x + cut P x y =
    cut (fun i j => P j i) x x + cut (fun i j => P j i) x y at summed
  rw [cut_swap P x x] at summed
  have cross := Nat.add_left_cancel summed
  calc
    _ = cut P x y + cut (fun i j => P j i) x y := congrArg (cut P x y + ·) cross
    _ = row (fun i => row (P i) y + row (fun j => P j i) y) x := (row_add _ _ _).symm
    _ = row (fun _ => y.length * b) x := by
      apply row_eq
      intro i hi
      rw [← row_add, ← row_const b y]
      exact row_eq _ _ _ (pair i hi)
    _ = _ := row_const _ _

theorem smaller_side_flip (a d b old new : Nat) (hb : 0 < b)
    (small : a+1 ≤ d)
    (before : old+old = (a+1)*(d*b)) (after : new+new = a*((d+1)*b)) :
    new < old := by
  have lt : a*b < d*b := Nat.mul_lt_mul_of_pos_right (by omega) hb
  rw [Nat.succ_mul] at before
  rw [Nat.succ_mul, Nat.mul_add] at after
  omega

/-- Move the leading vertex of a nonempty smaller side to the other side.
Lists may be ordered freely when instantiated with the two vertex sets. -/
theorem cut_flip (P : V → V → Nat) (v : V) (x y : List V) (b : Nat)
    (hb : 0 < b) (small : x.length+1 ≤ y.length)
    (bal : ∀ i ∈ v :: x, row (P i) (v :: x) + row (P i) y =
      row (fun j => P j i) (v :: x) + row (fun j => P j i) y)
    (allPair : ∀ i ∈ v :: x, ∀ j ∈ y, P i j + P j i = b)
    (movedPair : ∀ i ∈ x, P i v + P v i = b) :
    cut P x (v :: y) < cut P (v :: x) y := by
  apply smaller_side_flip x.length y.length b _ _ hb small
  · exact product_formula _ _ _ _ bal allPair
  · apply product_formula
    · intro i hi
      have h := bal i (List.mem_cons_of_mem v hi)
      change (P i v + row (P i) x) + row (P i) y =
        (P v i + row (fun j => P j i) x) + row (fun j => P j i) y at h
      change row (P i) x + (P i v + row (P i) y) =
        row (fun j => P j i) x + (P v i + row (fun j => P j i) y)
      omega
    · intro i hi j hj
      rcases List.mem_cons.mp hj with he | hj
      · subst j
        exact movedPair i hi
      · exact allPair i (List.mem_cons_of_mem v hi) j hj

#print axioms cut_flip
#print axioms product_formula
#print axioms smaller_side_flip
end Adam.PivotCut
