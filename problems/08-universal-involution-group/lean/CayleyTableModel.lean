import Universal

namespace UniversalInvolutionGroup.CayleyTableModel

structure Table (n size : Nat) where
  zero : Fin size
  right : Fin size → Fin n → Fin size
  left : Fin size → Fin n → Fin size
  rep : Fin size → List (Fin n)

def rightWalk (T : Table n size) (u : Fin size) : List (Fin n) → Fin size
  | [] => u
  | s :: tail => rightWalk T (T.right u s) tail

def leftWalk (T : Table n size) (u : Fin size) : List (Fin n) → Fin size
  | [] => u
  | s :: tail => leftWalk T (T.left u s) tail

structure Checked (T : Table n size) : Prop where
  right_involutive : ∀ u s, T.right (T.right u s) s = u
  left_involutive : ∀ u s, T.left (T.left u s) s = u
  commute : ∀ u s t, T.left (T.right u s) t = T.right (T.left u t) s
  right_rep : ∀ u, rightWalk T T.zero (T.rep u) = u
  left_rep : ∀ u, leftWalk T T.zero (T.rep u).reverse = u
  gen_agree : ∀ s, T.right T.zero s = T.left T.zero s

def mul (T : Table n size) (x y : Fin size) : Fin size :=
  rightWalk T x (T.rep y)

def gen (T : Table n size) (s : Fin n) : Fin size := T.right T.zero s

def inv (T : Table n size) (x : Fin size) : Fin size :=
  rightWalk T T.zero (T.rep x).reverse

private theorem leftWalk_right (T : Table n size) (C : Checked T)
    (u : Fin size) (s : Fin n) (word : List (Fin n)) :
    leftWalk T (T.right u s) word = T.right (leftWalk T u word) s := by
  induction word generalizing u with
  | nil => rfl
  | cons t tail ih =>
    change leftWalk T (T.left (T.right u s) t) tail =
      T.right (leftWalk T (T.left u t) tail) s
    rw [C.commute, ih]

theorem leftWalk_rightWalk (T : Table n size) (C : Checked T)
    (u : Fin size) (rightWord leftWord : List (Fin n)) :
    leftWalk T (rightWalk T u rightWord) leftWord =
      rightWalk T (leftWalk T u leftWord) rightWord := by
  induction rightWord generalizing u with
  | nil => rfl
  | cons s tail ih =>
    change leftWalk T (rightWalk T (T.right u s) tail) leftWord =
      rightWalk T (T.right (leftWalk T u leftWord) s) tail
    rw [ih, leftWalk_right T C]

theorem mul_leftWalk (T : Table n size) (C : Checked T) (x y : Fin size) :
    mul T x y = leftWalk T y (T.rep x).reverse := by
  calc
    mul T x y = rightWalk T (leftWalk T T.zero (T.rep x).reverse) (T.rep y) :=
      congrArg (fun u => rightWalk T u (T.rep y)) (C.left_rep x).symm
    _ = leftWalk T (rightWalk T T.zero (T.rep y)) (T.rep x).reverse :=
      (leftWalk_rightWalk T C _ _ _).symm
    _ = leftWalk T y (T.rep x).reverse :=
      congrArg (fun u => leftWalk T u (T.rep x).reverse) (C.right_rep y)

theorem mul_rightWalk (T : Table n size) (C : Checked T)
    (x y : Fin size) (word : List (Fin n)) :
    mul T x (rightWalk T y word) = rightWalk T (mul T x y) word := by
  rw [mul_leftWalk T C x (rightWalk T y word), mul_leftWalk T C x y,
    leftWalk_rightWalk T C]

theorem mul_gen (T : Table n size) (C : Checked T) (x : Fin size) (s : Fin n) :
    mul T x (gen T s) = T.right x s := by
  rw [mul_leftWalk T C]
  unfold gen
  rw [leftWalk_right T C, C.left_rep]

theorem one_mul (T : Table n size) (C : Checked T) (x : Fin size) :
    mul T T.zero x = x :=
  C.right_rep x

theorem mul_one (T : Table n size) (C : Checked T) (x : Fin size) :
    mul T x T.zero = x :=
  (mul_leftWalk T C x T.zero).trans (C.left_rep x)

theorem mul_assoc (T : Table n size) (C : Checked T) (x y z : Fin size) :
    mul T (mul T x y) z = mul T x (mul T y z) :=
  (mul_rightWalk T C x y (T.rep z)).symm

theorem rightWalk_append (T : Table n size) (u : Fin size) (p q : List (Fin n)) :
    rightWalk T u (p ++ q) = rightWalk T (rightWalk T u p) q := by
  induction p generalizing u with
  | nil => rfl
  | cons s p ih => exact ih (T.right u s)

theorem rightWalk_reverse (T : Table n size) (C : Checked T)
    (u : Fin size) (word : List (Fin n)) :
    rightWalk T (rightWalk T u word) word.reverse = u := by
  induction word generalizing u with
  | nil => rfl
  | cons s tail ih =>
    rw [List.reverse_cons, rightWalk_append]
    change T.right (rightWalk T (rightWalk T (T.right u s) tail) tail.reverse) s = u
    rw [ih, C.right_involutive]

theorem mul_inv (T : Table n size) (C : Checked T) (x : Fin size) :
    mul T x (inv T x) = T.zero := by
  unfold inv
  rw [mul_rightWalk T C, mul_one T C]
  have h := rightWalk_reverse T C T.zero (T.rep x)
  rwa [C.right_rep] at h

theorem inv_mul (T : Table n size) (C : Checked T) (x : Fin size) :
    mul T (inv T x) x = T.zero := by
  have h := rightWalk_reverse T C T.zero (T.rep x).reverse
  rw [List.reverse_reverse] at h
  exact h

/-- The checked table becomes a marked model once its square-one pair law
is supplied. The group axioms and marked squares follow from the walks. -/
def toModel (T : Table n size) (C : Checked T)
    (pair : ∀ x y, square (mul T) x = T.zero → square (mul T) y = T.zero →
      fourth (mul T) (mul T x y) = T.zero) : Model n (Fin size) where
  one := T.zero
  mul := mul T
  inv := inv T
  gen := gen T
  assoc := mul_assoc T C
  oneMul := one_mul T C
  mulOne := mul_one T C
  invMul := inv_mul T C
  mulInv := mul_inv T C
  genSq := by
    intro s
    change mul T (gen T s) (gen T s) = T.zero
    rw [mul_gen T C, gen, C.right_involutive]
  pair := pair

private def appendMarks (t : Term n) : List (Fin n) → Term n
  | [] => t
  | s :: tail => appendMarks (.mul t (.gen s)) tail

private theorem eval_appendMarks (T : Table n size) (C : Checked T)
    (pair : ∀ x y, square (mul T) x = T.zero → square (mul T) y = T.zero →
      fourth (mul T) (mul T x y) = T.zero)
    (t : Term n) (word : List (Fin n)) :
    eval (toModel T C pair) (appendMarks t word) =
      rightWalk T (eval (toModel T C pair) t) word := by
  induction word generalizing t with
  | nil => rfl
  | cons s tail ih =>
    rw [appendMarks, ih]
    change rightWalk T (mul T (eval (toModel T C pair) t) (gen T s)) tail =
      rightWalk T (T.right (eval (toModel T C pair) t) s) tail
    rw [mul_gen T C]

theorem generated (T : Table n size) (C : Checked T)
    (pair : ∀ x y, square (mul T) x = T.zero → square (mul T) y = T.zero →
      fourth (mul T) (mul T x y) = T.zero) (x : Fin size) :
    ∃ t, eval (toModel T C pair) t = x :=
  ⟨appendMarks .one (T.rep x),
    (eval_appendMarks T C pair .one (T.rep x)).trans (C.right_rep x)⟩

theorem lift_onto (T : Table n size) (C : Checked T)
    (pair : ∀ x y, square (mul T) x = T.zero → square (mul T) y = T.zero →
      fourth (mul T) (mul T x y) = T.zero) (y : Fin size) :
    ∃ x : Universal n, lift (toModel T C pair) x = y :=
  lift_surjective (toModel T C pair) (generated T C pair) y

end UniversalInvolutionGroup.CayleyTableModel
