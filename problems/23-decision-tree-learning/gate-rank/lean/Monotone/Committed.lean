import Monotone.Lifts

/-! Logical commitments can be made before a block has physically
finished. The diagonal of an increasing block is the identity or a
constant. The proofs only assume this endpoint property. -/

namespace CubeTree.Committed
open Function Finset

variable {I X : Type} [DecidableEq I]

def outer (H : (I → Bool) → Bool) (R : I → X → Bool) (x : I → X) : Bool :=
  H fun i => R i (x i)

def diag (e : Bool → X) (H : (I → Bool) → Bool) (R : I → X → Bool)
    (z : I → Bool) : Bool :=
  outer H R (fun i => e (z i))

def Normal (e : Bool → X) (R : I → X → Bool) : Prop :=
  ∀ i x, R i (e (R i x)) = R i x

def Skips (h : (I → Bool) → Bool) (i : I) : Prop :=
  ∀ z b, h (update z i b) = h z

omit [DecidableEq I] in
theorem same_diag (e : Bool → X) {H : (I → Bool) → Bool} {R S : I → X → Bool}
    (agree : outer H R = outer H S) : diag e H R = diag e H S := by
  funext z
  exact congrFun agree (fun i => e (z i))

variable {e : Bool → X} {H : (I → Bool) → Bool} {R S : I → X → Bool}

theorem one_point (good : Normal e R) (z : I → Bool) (i : I) (x : X) :
    diag e H R (update z i (R i x)) =
      outer H R (update (fun j => e (z j)) i x) := by
  unfold diag outer
  apply congrArg H
  funext j
  by_cases h : j = i
  · subst j
    simp [good i x]
  · simp [Function.update_of_ne h]

theorem ignored_if_changed (r : Normal e R) (s : Normal e S)
    (agree : outer H R = outer H S) (i : I) (changed : R i ≠ S i) :
    Skips (diag e H R) i := by
  have witness : ∃ x, R i x ≠ S i x := by
    by_contra! h
    exact changed (funext h)
  obtain ⟨x,diff⟩ := witness
  intro z b
  have equal : diag e H R (update z i (R i x)) =
      diag e H R (update z i (S i x)) := by
    calc
      _ = _ := one_point r z i x
      _ = outer H S (update (fun j => e (z j)) i x) := congrFun agree _
      _ = diag e H S (update z i (S i x)) := (one_point s z i x).symm
      _ = _ := (congrFun (same_diag e agree) _).symm
  have choose : ∀ u v, diag e H R (update z i u) = diag e H R (update z i v) := by
    intro u v
    cases hu : R i x <;> cases hv : S i x <;> simp [hu,hv] at diff equal
    · cases u <;> cases v <;> first | rfl | exact equal | exact equal.symm
    · cases u <;> cases v <;> first | rfl | exact equal | exact equal.symm
  simpa using choose b (z i)

theorem active_equal (r : Normal e R) (s : Normal e S)
    (agree : outer H R = outer H S) (i : I) (live : ¬ Skips (diag e H R) i) :
    R i = S i := by
  by_contra changed
  exact live (ignored_if_changed r s agree i changed)

def put (A : Finset I) (y z : I → Bool) (i : I) : Bool :=
  if i ∈ A then y i else z i

theorem add_pin (A : Finset I) (y z : I → Bool) (i : I) :
    put (insert i A) y z = update (put A y z) i (y i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [put]
  · simp [put,Function.update_of_ne h,h]

theorem forget {g : (I → Bool) → Bool} (A T : Finset I) (y z : I → Bool)
    (free : ∀ i ∈ A, i ∉ T → Skips g i) :
    g (put A y z) = g (put (A ∩ T) y z) := by
  induction A using Finset.induction_on generalizing z with
  | empty => simp
  | @insert i A hi ih =>
    have sub : ∀ j ∈ A, j ∉ T → Skips g j :=
      fun j hj => free j (mem_insert_of_mem hj)
    by_cases h : i ∈ T
    · have lhs : put (insert i A) y z = put A y (update z i (y i)) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [put,hi]
        · simp [put,hj,Function.update_of_ne hj]
      have rhs : put (insert i A ∩ T) y z = put (A ∩ T) y (update z i (y i)) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [put,hi,h]
        · simp [put,hj,Function.update_of_ne hj]
      rw [lhs,rhs]
      exact ih _ sub
    · have erase : insert i A ∩ T = A ∩ T := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [h]
        · simp [hj]
      rw [erase, add_pin, free i (by simp) h]
      exact ih _ sub

/-- A is the set of commitments. Outside T the competing
representative has left a block untouched. If the actual block
has changed at each commitment, all commitments outside T can
be omitted in the logical representative. -/
theorem retain_touched (r : Normal e R) (s : Normal e S)
    (agree : outer H R = outer H S) (A T : Finset I) (y z : I → Bool)
    (changed : ∀ i ∈ A, i ∉ T → R i ≠ S i) :
    diag e H R (put A y z) = diag e H S (put (A ∩ T) y z) := by
  have free : ∀ i ∈ A, i ∉ T → Skips (diag e H R) i :=
    fun i h k => ignored_if_changed r s agree i (changed i h k)
  rw [forget A T y z free, same_diag e agree]


/- If dropping any of the available cliques would lose a position
of a particular block, all other touched blocks neighbor it.
Here V indexes physical positions, and J indexes the cliques. -/
omit [DecidableEq I] in
theorem all_meet {V J : Type} (block : V → I) (covered : Set V)
    (masks : J → Set V) (edge : I → I → Prop) (i : I)
    (union : ∀ v ∈ covered, ∃ j, v ∈ masks j)
    (clique : ∀ j, ∀ u ∈ masks j, ∀ v ∈ masks j, block u ≠ block v → edge (block u) (block v))
    (needed : ∀ j, ¬ ∀ v ∈ covered, block v = i → ∃ k, k ≠ j ∧ v ∈ masks k)
    (v : V) (hv : v ∈ covered) (other : i ≠ block v) : edge i (block v) := by
  obtain ⟨j,m⟩ := union v hv
  by_contra bad
  apply needed j
  intro u hu h
  obtain ⟨k,kb⟩ := union u hu
  refine ⟨k,?_,kb⟩
  intro eq
  subst k
  exact bad (by simpa [h] using clique j u kb v m (by simpa [h] using other))

end CubeTree.Committed
