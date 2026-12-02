import Lean

namespace DecisionTreeLearning.OrbitLearning

variable {Point : Type}

/-- Disagreements counted over an enumerated sample. The uniform defect
probability on a nonempty sample is this count divided by its length. -/
def disagreementCount (sample : List Point) (f g : Point → Bool) : Nat :=
  sample.countP (fun x => f x != g x)

theorem disagreementTriangle (sample : List Point) (f g h : Point → Bool) :
    disagreementCount sample f h ≤
      disagreementCount sample f g + disagreementCount sample g h := by
  induction sample with
  | nil => simp [disagreementCount]
  | cons x xs ih =>
    unfold disagreementCount at ih ⊢
    simp only [List.countP_cons]
    cases hf : f x <;> cases hg : g x <;> cases hh : h x <;>
      simp [hf, hg, hh] <;> omega

/-- A sample permutation preserves the disagreement count of two labels
when both are pulled back along the permutation. -/
theorem disagreementPullback (sample : List Point) (move : Point → Point)
    (f g : Point → Bool) (preserves : List.Perm (sample.map move) sample) :
    disagreementCount sample (fun x => f (move x)) (fun x => g (move x)) =
      disagreementCount sample f g := by
  have countEq := preserves.countP_eq (fun x => f x != g x)
  simpa [disagreementCount, Function.comp_def] using countEq

/-- Apply the first listed move first. -/
def applyWord : List (Point → Point) → Point → Point
  | [], x => x
  | g :: gs, x => applyWord gs (g x)

theorem wordPreserves (sample : List Point) (moves : List (Point → Point))
    (preserves : ∀ g ∈ moves, List.Perm (sample.map g) sample) :
    List.Perm (sample.map (applyWord moves)) sample := by
  induction moves with
  | nil => simp [applyWord]
  | cons g gs ih =>
    have head := preserves g (by simp)
    have tail := ih (fun move hm => preserves move (by simp [hm]))
    have composed := List.Perm.trans (head.map (applyWord gs)) tail
    simpa [applyWord, Function.comp_def] using composed

/-- The defect of a word is bounded by the sum of its individual move
defects, each measured on the original sample. Every move must preserve
the sample as a multiset, which allows the same estimate at intermediate
points along the word. -/
theorem wordDefectBound (sample : List Point) (f : Point → Bool)
    (moves : List (Point → Point))
    (preserves : ∀ g ∈ moves, List.Perm (sample.map g) sample) :
    disagreementCount sample f (fun x => f (applyWord moves x)) ≤
      (moves.map (fun g => disagreementCount sample f (fun x => f (g x)))).sum := by
  induction moves with
  | nil => simp [applyWord, disagreementCount]
  | cons g gs ih =>
    have head := preserves g (by simp)
    have tail := ih (fun move hm => preserves move (by simp [hm]))
    have triangle := disagreementTriangle sample f (fun x => f (g x))
      (fun x => f (applyWord gs (g x)))
    have invariant := disagreementPullback sample g f (fun x => f (applyWord gs x)) head
    rw [invariant] at triangle
    simp only [applyWord, List.map_cons, List.sum_cons]
    exact Nat.le_trans triangle (Nat.add_le_add_left tail _)

/-- A word of length `m` in moves of defect at most `tau` disagrees on
at most `m * tau` sample entries. The same inequality, normalized by
sample size, is the uniform probability union bound. -/
theorem wordUniformDefectBound (sample : List Point) (f : Point → Bool)
    (moves : List (Point → Point)) (tau : Nat)
    (preserves : ∀ g ∈ moves, List.Perm (sample.map g) sample)
    (defect : ∀ g ∈ moves, disagreementCount sample f (fun x => f (g x)) ≤ tau) :
    disagreementCount sample f (fun x => f (applyWord moves x)) ≤ moves.length * tau := by
  apply Nat.le_trans (wordDefectBound sample f moves preserves)
  clear preserves
  induction moves with
  | nil => simp
  | cons g gs ih =>
    have head := defect g (by simp)
    have tail := ih (fun move hm => defect move (by simp [hm]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (gs.length * tau)]
    exact Nat.add_le_add head tail

end DecisionTreeLearning.OrbitLearning
