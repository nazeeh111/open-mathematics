import Std

/-!
An orbit horizon needs only labeled transitions and an equivariant projection.
The target ball must cover the target's reachable states, and projection must
separate points of the source ball one step beyond the proposed horizon.
Neither the source nor the label type is assumed finite.
-/

namespace OrbitHorizon

universe u v w

variable {A : Type u} {B : Type v} {Label : Type w}

def walk (step : A → Label → A) (x : A) : List Label → A
  | [] => x
  | s :: word => walk step (step x s) word

/-- The states reachable by a word of length at most `radius`. -/
def Ball (step : A → Label → A) (root : A) (radius : Nat) (x : A) : Prop :=
  ∃ word : List Label, word.length ≤ radius ∧ walk step root word = x

/-- Reachability by finitely many labeled transitions. -/
inductive Orbit (step : A → Label → A) (root : A) : A → Prop where
  | base : Orbit step root root
  | advance (label : Label) : Orbit step root x → Orbit step root (step x label)

def Equivariant (step : A → Label → A) (modelStep : B → Label → B)
    (project : A → B) : Prop :=
  ∀ x s, project (step x s) = modelStep (project x) s

theorem walk_append (step : A → Label → A) (x : A) (u v : List Label) :
    walk step x (u ++ v) = walk step (walk step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons s tail ih => exact ih (step x s)

theorem walk_project {step : A → Label → A} {modelStep : B → Label → B}
    {project : A → B} (equivariant : Equivariant step modelStep project)
    (x : A) (word : List Label) :
    project (walk step x word) = walk modelStep (project x) word := by
  induction word generalizing x with
  | nil => rfl
  | cons s tail ih =>
    change project (walk step (step x s) tail) = walk modelStep (modelStep (project x) s) tail
    rw [ih, equivariant]

theorem Orbit.walk_mem {step : A → Label → A} {root x : A}
    (hx : Orbit step root x) (word : List Label) : Orbit step root (walk step x word) := by
  induction word generalizing x with
  | nil => exact hx
  | cons s tail ih => exact ih (.advance s hx)

theorem Ball.orbit {step : A → Label → A} {root x : A} {radius : Nat}
    (h : Ball step root radius x) : Orbit step root x := by
  obtain ⟨word, _, rfl⟩ := h
  exact Orbit.walk_mem .base word

theorem Ball.monotone {step : A → Label → A} {root x : A} {r R : Nat}
    (h : Ball step root r x) (le : r ≤ R) : Ball step root R x := by
  obtain ⟨word, hword, hx⟩ := h
  exact ⟨word, Nat.le_trans hword le, hx⟩

/-- Every reachable source state has a representative word of length at
most `r`. The injectivity premise concerns the full source ball of radius
`r+1`, including the successors of points in the radius-`r` ball. -/
theorem orbit_in_ball {step : A → Label → A} {modelStep : B → Label → B}
    (project : A → B) (equivariant : Equivariant step modelStep project)
    (root : A) (r : Nat)
    (targetCover : ∀ y, Orbit modelStep (project root) y →
      Ball modelStep (project root) r y)
    (separates : ∀ x y, Ball step root (r + 1) x → Ball step root (r + 1) y →
      project x = project y → x = y)
    {x : A} (reachable : Orbit step root x) : Ball step root r x := by
  induction reachable with
  | base => exact ⟨[], Nat.zero_le r, rfl⟩
  | @advance u s _ ih =>
    obtain ⟨word, hw, rfl⟩ := ih
    let next := step (walk step root word) s
    have nextWord : walk step root (word ++ [s]) = next := by
      rw [walk_append]
      rfl
    have nextBall : Ball step root (r + 1) next := by
      refine ⟨word ++ [s], ?_, nextWord⟩
      simpa using Nat.succ_le_succ hw
    have reaches : Orbit modelStep (project root) (project next) := by
      rw [← nextWord, walk_project equivariant]
      exact Orbit.walk_mem .base (word ++ [s])
    obtain ⟨short, hshort, hproj⟩ := targetCover _ reaches
    have shortBall : Ball step root r (walk step root short) := ⟨short, hshort, rfl⟩
    have projections : project (walk step root short) = project next :=
      (walk_project equivariant root short).trans hproj
    exact ⟨short, hshort,
      separates _ _ (shortBall.monotone (Nat.le_succ r)) nextBall projections⟩

/-- After the horizon closes, the projection separates the entire source orbit. -/
theorem orbit_projection_injective {step : A → Label → A} {modelStep : B → Label → B}
    (project : A → B) (equivariant : Equivariant step modelStep project)
    (root : A) (r : Nat)
    (targetCover : ∀ y, Orbit modelStep (project root) y →
      Ball modelStep (project root) r y)
    (separates : ∀ x y, Ball step root (r + 1) x → Ball step root (r + 1) y →
      project x = project y → x = y)
    {x y : A} (hx : Orbit step root x) (hy : Orbit step root y)
    (hp : project x = project y) : x = y :=
  separates x y
    ((orbit_in_ball project equivariant root r targetCover separates hx).monotone (Nat.le_succ r))
    ((orbit_in_ball project equivariant root r targetCover separates hy).monotone (Nat.le_succ r))
    hp

/-- A finite target supplies an explicit injection of the source orbit into
`Fin m`, so its cardinality is at most `m`. -/
theorem finite_orbit_bound {step : A → Label → A} {m : Nat}
    {modelStep : Fin m → Label → Fin m}
    (project : A → Fin m) (equivariant : Equivariant step modelStep project)
    (root : A) (r : Nat)
    (targetCover : ∀ y, Orbit modelStep (project root) y →
      Ball modelStep (project root) r y)
    (separates : ∀ x y, Ball step root (r + 1) x → Ball step root (r + 1) y →
      project x = project y → x = y) :
    ∃ code : {x : A // Orbit step root x} → Fin m,
      ∀ x y, code x = code y → x = y := by
  refine ⟨fun x => project x.val, ?_⟩
  intro x y h
  exact Subtype.ext
    (orbit_projection_injective project equivariant root r targetCover separates x.property y.property h)

end OrbitHorizon
