import Universal

namespace UniversalInvolutionGroup.CayleyPaths

def step (M : Model n A) (u : A) (s : Fin n) : A :=
  M.mul u (M.gen s)

def walk (M : Model n A) (u : A) : List (Fin n) → A
  | [] => u
  | s :: tail => walk M (step M u s) tail

/-- A directed path certified by its individual marked Cayley transitions. -/
inductive Path (M : Model n A) : A → List (Fin n) → A → Prop where
  | nil : Path M u [] u
  | cons : step M u s = v → Path M v tail w → Path M u (s :: tail) w

theorem Path.walk_eq {M : Model n A} {u v : A} {word : List (Fin n)}
    (h : Path M u word v) : walk M u word = v := by
  induction h with
  | nil => rfl
  | cons edge _ ih =>
    rw [walk, edge]
    exact ih

theorem step_step (M : Model n A) (u : A) (s : Fin n) :
    step M (step M u s) s = u := by
  unfold step
  rw [M.assoc, show M.mul (M.gen s) (M.gen s) = M.one from M.genSq s, M.mulOne]

theorem reverseEdge (M : Model n A) {u v : A} {s : Fin n} (h : step M u s = v) :
    step M v s = u := by
  rw [← h, step_step]

theorem walk_injective (M : Model n A) (word : List (Fin n)) {u v : A}
    (h : walk M u word = walk M v word) : u = v := by
  induction word generalizing u v with
  | nil => exact h
  | cons s tail ih =>
    have he : step M u s = step M v s := ih h
    simpa only [step_step] using congrArg (fun x => step M x s) he

/-- The known tail and the relator loop have the same endpoint, so their
starting vertices coincide. -/
theorem missingEdge (M : Model n A) {u v : A} {s : Fin n} {tail : List (Fin n)}
    (loop : walk M u (s :: tail) = u) (known : Path M v tail u) :
    step M u s = v :=
  walk_injective M tail (loop.trans known.walk_eq.symm)

theorem walk_mul (M : Model n A) (u v : A) (word : List (Fin n)) :
    walk M (M.mul u v) word = M.mul u (walk M v word) := by
  induction word generalizing v with
  | nil => rfl
  | cons s tail ih =>
    change walk M (M.mul (M.mul u v) (M.gen s)) tail =
      M.mul u (walk M (M.mul v (M.gen s)) tail)
    rw [M.assoc]
    exact ih _

/-- A relator check at the identity supplies a loop at every vertex. -/
theorem loop_of_identity (M : Model n A) {word : List (Fin n)}
    (h : walk M M.one word = M.one) (u : A) : walk M u word = u := by
  calc
    walk M u word = walk M (M.mul u M.one) word := by rw [M.mulOne]
    _ = M.mul u (walk M M.one word) := walk_mul M u M.one word
    _ = u := by rw [h, M.mulOne]

end UniversalInvolutionGroup.CayleyPaths
