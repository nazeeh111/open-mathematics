import CayleyPaths
import Residual

namespace UniversalInvolutionGroup.TwistedPaths

def step (M : Model n A) (e : Fin n → A) (u : A) (s : Fin n) : A :=
  M.mul (M.inv (e s)) (M.mul u (M.gen s))

def walk (M : Model n A) (e : Fin n → A) (u : A) : List (Fin n) → A
  | [] => u
  | s :: tail => walk M e (step M e u s) tail

inductive Path (M : Model n A) (e : Fin n → A) : A → List (Fin n) → A → Prop where
  | nil : Path M e u [] u
  | cons : step M e u s = v → Path M e v tail w → Path M e u (s :: tail) w

theorem Path.walk_eq {M : Model n A} {e : Fin n → A} {u v : A} {word : List (Fin n)}
    (h : Path M e u word v) : walk M e u word = v := by
  induction h with
  | nil => rfl
  | cons edge _ ih =>
    rw [walk, edge]
    exact ih

theorem step_step (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) (u : A) (s : Fin n) :
    step M e (step M e u s) s = u := by
  have hi : M.inv (e s) = e s := M.groupLaws.inverse_unique (esq s)
  unfold step
  simp only [hi, M.assoc]
  rw [← M.assoc (e s), show M.mul (e s) (e s) = M.one from esq s, M.oneMul,
    show M.mul (M.gen s) (M.gen s) = M.one from M.genSq s, M.mulOne]

theorem reverseEdge (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) {u v : A} {s : Fin n}
    (h : step M e u s = v) : step M e v s = u := by
  rw [← h, step_step M e esq]

theorem walk_injective (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) (word : List (Fin n)) {u v : A}
    (h : walk M e u word = walk M e v word) : u = v := by
  induction word generalizing u v with
  | nil => exact h
  | cons s tail ih =>
    have he : step M e u s = step M e v s := ih h
    simpa only [step_step M e esq] using congrArg (fun x => step M e x s) he

theorem walk_append (M : Model n A) (e : Fin n → A) (u : A)
    (left right : List (Fin n)) :
    walk M e u (left ++ right) = walk M e (walk M e u left) right := by
  induction left generalizing u with
  | nil => rfl
  | cons s tail ih => exact ih (step M e u s)

theorem walk_reverse (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) (u : A) (word : List (Fin n)) :
    walk M e (walk M e u word) word.reverse = u := by
  induction word generalizing u with
  | nil => rfl
  | cons s tail ih =>
    rw [List.reverse_cons, walk_append]
    change step M e (walk M e (walk M e (step M e u s) tail) tail.reverse) s = u
    rw [ih, step_step M e esq]

theorem missingEdge (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) {u v : A} {s : Fin n}
    {tail : List (Fin n)} (loop : walk M e u (s :: tail) = u)
    (known : Path M e v tail u) : step M e u s = v :=
  walk_injective M e esq tail (loop.trans known.walk_eq.symm)

/-- Fill the unknown edge between a certified prefix and suffix of a loop. -/
theorem fill (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) {start u v : A} {s : Fin n}
    {pre post : List (Fin n)} (loop : walk M e start (pre ++ s :: post) = start)
    (before : Path M e start pre u) (after : Path M e v post start) :
    step M e u s = v := by
  rw [walk_append, before.walk_eq] at loop
  exact walk_injective M e esq post (loop.trans after.walk_eq.symm)

private theorem ordinary_cons (M : Model n A) (s : Fin n) (tail : List (Fin n)) :
    CayleyPaths.walk M M.one (s :: tail) =
      M.mul (M.gen s) (CayleyPaths.walk M M.one tail) := by
  change CayleyPaths.walk M (M.mul M.one (M.gen s)) tail = _
  rw [M.oneMul]
  have h := CayleyPaths.walk_mul M (M.gen s) M.one tail
  rwa [M.mulOne] at h

/-- The twisted endpoint is the right word multiplied on the left by
the inverse of the erased word. -/
theorem walk_eq (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) (u : A) (word : List (Fin n)) :
    walk M e u word =
      M.mul (M.inv (CayleyPaths.walk (M.rename e esq) M.one word))
        (M.mul u (CayleyPaths.walk M M.one word)) := by
  induction word generalizing u with
  | nil =>
    change u = M.mul (M.inv M.one) (M.mul u M.one)
    have hinv : M.inv M.one = M.one := M.groupLaws.inverse_unique (M.oneMul M.one)
    rw [hinv, M.oneMul, M.mulOne]
  | cons s tail ih =>
    rw [walk, ih, ordinary_cons M]
    have hleft : CayleyPaths.walk (M.rename e esq) M.one (s :: tail) =
        M.mul (e s) (CayleyPaths.walk (M.rename e esq) M.one tail) :=
      ordinary_cons (M.rename e esq) s tail
    rw [hleft]
    have hinv : ∀ a b, M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) :=
      M.groupLaws.inv_mul
    simp only [hinv, step, M.assoc]

theorem loop_of_endpoint_eq (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) {u : A} {word : List (Fin n)}
    (h : M.mul u (CayleyPaths.walk M M.one word) =
      M.mul (CayleyPaths.walk (M.rename e esq) M.one word) u) :
    walk M e u word = u := by
  rw [walk_eq M e esq, h, ← M.assoc, M.invMul, M.oneMul]

theorem loop (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) {word : List (Fin n)}
    (rightIdentity : CayleyPaths.walk M M.one word = M.one)
    (leftIdentity : CayleyPaths.walk (M.rename e esq) M.one word = M.one) (u : A) :
    walk M e u word = u := by
  apply loop_of_endpoint_eq M e esq
  rw [rightIdentity, leftIdentity, M.mulOne, M.oneMul]

/-- Equal ordinary endpoints in both markings allow one path to be
followed forward and the other backward. -/
theorem loop_of_equal_words (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) {left right : List (Fin n)}
    (hM : CayleyPaths.walk M M.one left = CayleyPaths.walk M M.one right)
    (hN : CayleyPaths.walk (M.rename e esq) M.one left =
      CayleyPaths.walk (M.rename e esq) M.one right) (u : A) :
    walk M e u (left ++ right.reverse) = u := by
  have he : walk M e u left = walk M e u right := by
    rw [walk_eq M e esq, walk_eq M e esq, hM, hN]
  rw [walk_append, he, walk_reverse M e esq]

/-- A closed twisted walk at the identity certifies an unchanged ordinary word. -/
theorem unchanged_of_closed (M : Model n A) (e : Fin n → A)
    (esq : ∀ s, square M.mul (e s) = M.one) {word : List (Fin n)}
    (closed : walk M e M.one word = M.one) :
    CayleyPaths.walk M M.one word = CayleyPaths.walk (M.rename e esq) M.one word := by
  let x := CayleyPaths.walk (M.rename e esq) M.one word
  let y := CayleyPaths.walk M M.one word
  rw [walk_eq M e esq, M.oneMul] at closed
  change M.mul (M.inv x) y = M.one at closed
  have h := congrArg (M.mul x) closed
  rwa [← M.assoc, M.mulInv, M.oneMul, M.mulOne] at h

end UniversalInvolutionGroup.TwistedPaths
