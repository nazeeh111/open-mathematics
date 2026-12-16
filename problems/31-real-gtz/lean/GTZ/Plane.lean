import GTZ.Pack
import GTZ.Boxes

/-!
The first twenty coefficients multiply squared minors. The other nineteen
multiply signed minors, since the coordinate at zero already equals one.
-/
namespace GTZ.Cert
open GTZ.Pack

noncomputable def weight (p : Vector20) (i : ℕ) : ℝ :=
  if i < 20 then p ⟨i % 20, Nat.mod_lt _ (by decide)⟩ ^ 2
  else p ⟨(i + 1) % 20, Nat.mod_lt _ (by decide)⟩

def Q (i : Index) : Code := atom i.val

def P (i : Index) : Code := if i.val = 0 then Q 0 else atom (19 + i.val)

theorem repQ (p : Vector20) (i : Index) : Rep (weight p) (Q i) (squares p i) := by
  have he : weight p i.val = squares p i := by
    simp only [weight, if_pos i.isLt, Nat.mod_eq_of_lt i.isLt, squares]
  rw [← he]
  exact rep_atom _ _

theorem repP {p : Vector20} (hc : Coordinates p) (i : Index) :
    Rep (weight p) (P i) (p i) := by
  unfold P
  split
  next h =>
    have hi : i = 0 := Fin.ext h
    subst i
    simpa only [squares, hc.one, one_pow] using repQ p 0
  next h =>
    have he : weight p (19 + i.val) = p i := by
      rw [weight, if_neg (by omega)]
      exact congrArg p (Fin.ext (by dsimp; omega))
    rw [← he]
    exact rep_atom _ _

private def total : {n : ℕ} → (Fin n → Code) → Code
  | 0, _ => zero
  | n+1, f => (f 0).add (total (fun i : Fin n => f i.succ))

private theorem repTotal {n : ℕ} {w : ℕ → ℝ} {f : Fin n → Code} {x : Fin n → ℝ}
    (h : ∀ i, Rep w (f i) (x i)) : Rep w (total f) (∑ i, x i) := by
  induction n with
  | zero =>
    simpa [total] using rep_zero w
  | succ n ih =>
    rw [total, Fin.sum_univ_succ]
    exact (h 0).add (ih (fun i => h i.succ))

def near (i : Index) : Code :=
  total fun a : Fin 3 => total fun b : Fin 3 => Q (step i a b)

theorem repNear (p : Vector20) (i : Index) :
    Rep (weight p) (near i) (nearSum (squares p) i) :=
  repTotal fun a : Fin 3 => repTotal fun b : Fin 3 => repQ p (step i a b)

def inactive (s : Shape) : Code :=
  total fun i : Index => if s.active i then zero else Q i

theorem repInactive (p : Vector20) (s : Shape) :
    Rep (weight p) (inactive s) (∑ i : Index, if s.active i then (0 : ℝ) else p i ^ 2) := by
  unfold inactive
  refine repTotal fun i => ?_
  by_cases h : s.active i = true
  · simp only [if_pos h]
    exact rep_zero _
  · simp only [if_neg h]
    exact repQ p i

end GTZ.Cert
