import Std

namespace AJT

abbrev F5 := Fin 5

/-- A row with a nonzero coefficient in the coordinate being assigned. -/
structure Row where
  intercept : F5
  slope : F5
  active : slope ≠ 0

def Row.eval (r : Row) (t : F5) := r.intercept + r.slope * t

private def choose (p : F5 → Bool) : F5 :=
  if p 1 then 1 else if p 2 then 2 else if p 3 then 3 else if p 4 then 4 else 0

private theorem rootTable :
    ∀ a b : F5, b ≠ 0 → ∀ t : F5,
      a + b * t = 0 → t = choose (fun x => a + b * x == 0) := by decide

private theorem avoidThree :
    ∀ a b c : F5, let t := choose (fun x => x != a && x != b && x != c)
      t ≠ 0 ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c := by decide

theorem extendThree (r s u : Row) :
    ∃ t : F5, t ≠ 0 ∧ r.eval t ≠ 0 ∧ s.eval t ≠ 0 ∧ u.eval t ≠ 0 := by
  let a := choose (fun x => r.intercept + r.slope * x == 0)
  have ha := rootTable r.intercept _ r.active
  let b := choose (fun x => s.intercept + s.slope * x == 0)
  have hb := rootTable s.intercept _ s.active
  let c := choose (fun x => u.intercept + u.slope * x == 0)
  have hc := rootTable u.intercept _ u.active
  let t := choose (fun x => x != a && x != b && x != c)
  obtain ⟨ht, hta, htb, htc⟩ := avoidThree a b c
  exact ⟨t, ht, fun h => hta (ha t h), fun h => htb (hb t h), fun h => htc (hc t h)⟩

/-- Three newly completed rows per assigned variable. Each intercept
may depend on all previously chosen coordinates. Fewer rows can be padded
by the harmless row 0 + 1*t. -/
inductive Stages where
  | done
  | step (r s u : Row) (next : F5 → Stages)

def Works : Stages → List F5 → Prop
  | .done, xs => xs = []
  | .step _ _ _ _, [] => False
  | .step r s u next, t :: xs =>
    t ≠ 0 ∧ r.eval t ≠ 0 ∧ s.eval t ≠ 0 ∧ u.eval t ≠ 0 ∧ Works (next t) xs

theorem solveStages (stages : Stages) : ∃ xs, Works stages xs := by
  induction stages with
  | done => exact ⟨[], rfl⟩
  | step r s u next ih =>
    obtain ⟨t, ht, hr, hs, hu⟩ := extendThree r s u
    obtain ⟨xs, hxs⟩ := ih t
    exact ⟨t :: xs, ht, hr, hs, hu, hxs⟩

#print axioms solveStages
/-- Dense finite-coordinate dot product, peeling the first column. -/
def dot : {n : Nat} → (Fin n → F5) → (Fin n → F5) → F5
  | 0, _, _ => 0
  | _ + 1, a, x => a 0 * x 0 + dot (fun i => a i.succ) (fun i => x i.succ)

/-- Insert a new first column. Rows indexed by R are inherited from the
smaller matrix with zero in that column. The three additional rows have
nonzero entries in that column and arbitrary entries elsewhere. -/
theorem extendMatrix {n : Nat} {R : Type}
    (A : Sum R (Fin 3) → Fin (n+1) → F5)
    (hold : ∀ i, A (.inl i) 0 = 0)
    (hnew : ∀ i, A (.inr i) 0 ≠ 0)
    (x : Fin n → F5) (hx : ∀ i, x i ≠ 0)
    (hrows : ∀ i, dot (fun j => A (.inl i) j.succ) x ≠ 0) :
    ∃ y : Fin (n+1) → F5, (∀ j, y j ≠ 0) ∧ (∀ i, dot (A i) y ≠ 0) := by
  let row (i : Fin 3) : Row :=
    ⟨dot (fun j => A (.inr i) j.succ) x, A (.inr i) 0, hnew i⟩
  obtain ⟨t, ht, h0, h1, h2⟩ := extendThree (row 0) (row 1) (row 2)
  let y : Fin (n+1) → F5 := Fin.cases t (fun i => x i)
  refine ⟨y, Fin.cases ht (fun i => hx i), ?_⟩
  intro i
  cases i with
  | inl i =>
    have hz : ∀ b c : F5, 0*b+c=c := by decide
    simpa [dot, y, hold, hz] using hrows i
  | inr i =>
    have hi : (row i).eval t ≠ 0 := by
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
    have hc : ∀ a b : F5, a+b=b+a := by decide
    change dot (fun j => A (.inr i) j.succ) x + A (.inr i) 0 * t ≠ 0 at hi
    rw [hc] at hi
    exact hi

#print axioms extendMatrix
end AJT
