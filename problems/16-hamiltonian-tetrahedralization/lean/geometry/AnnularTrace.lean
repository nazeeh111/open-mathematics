import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Two discrete calculations for spanning paths on a cylinder. The first
uses the four possible transitions of the height at a gap. The second
characterizes exactly the endpoint tests of the two numerical counts
in an even number of layers. Neither model takes a geometric object as
input. All data restrictions used below are explicit.
-/
namespace AnnularTrace

def weight (g x : ℕ) : ℕ := x + 2 * (g * x)

-- Split the signed boundary term into two nonnegative parts.
def pos (a : Bool) (x : ℕ) : ℕ := if a then x+1 else 0
def neg (a : Bool) (x : ℕ) : ℕ := if a then 0 else x

/-- A local row of the four-case table. The inputs l, x, r are three
consecutive heights, y is the new middle height. The two numbers g and
d count vacant sides in the old and new middle gap. -/
def Row (a b : Bool) (l x r y g d : ℕ) : Prop :=
  y ≤ x+1 ∧ match a, b with
  | false, false => d = g ∧ y ≤ l
  | true,  true  => d = g ∧ y ≤ r
  | false, true  => d = g+1 ∧ y ≤ l ∧ y ≤ r
  | true,  false => g = d+1

theorem local_bound {a b : Bool} {l x r y g d : ℕ}
    (step : Row a b l x r y g d) :
    weight d y + pos a x + neg b x ≤
    weight g x + 2*g + pos b r + neg a l := by
  have h := step.1
  have hg : g*y ≤ g*x + g := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left g h
  have hd : d*y ≤ d*x + d := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left d h
  cases a <;> cases b <;> simp only [Row, weight, pos, neg,
    Bool.false_eq_true, if_false, if_true] at step ⊢
  · rw [step.2.1]
    omega
  · rw [step.2.1, Nat.succ_mul g y]
    omega
  · rw [step.2, Nat.succ_mul d x]
    omega
  · rw [step.2.1]
    omega

/-- Telescope the two boundary terms along all cycles of a permutation. -/
theorem layer_bound {I : Type*} [Fintype I] (next : Equiv.Perm I)
    (a : I → Bool) (x y g d : I → ℕ)
    (step : ∀ i, Row (a i) (a (next i)) (x (next.symm i))
      (x i) (x (next i)) (y i) (g i) (d i)) :
    (∑ i, weight (d i) (y i)) ≤
    (∑ i, weight (g i) (x i)) + 2*(∑ i, g i) := by
  have hl := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => local_bound (step i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hl
  have hp := Equiv.sum_comp next (fun i => pos (a i) (x i))
  have hn := Equiv.sum_comp next (fun i => neg (a i) (x (next.symm i)))
  simp only [Equiv.symm_apply_apply] at hn
  omega

/-- b counts regions of one parity and s counts spare positions there.
The indices are the length and the final b,s. -/
inductive Trace (k h : ℕ) : ℕ → ℕ → ℕ → Prop
  | start (hk : 1 ≤ k) : Trace k h 0 1 0
  | step {n b s c t : ℕ} (before : Trace k h n b s)
      (lo : 1 ≤ c) (hi : c ≤ k) (cap : t ≤ h)
      (balance : b+c+t = k+1+s) : Trace k h (n+1) c t

theorem Trace.valid {k h n b s : ℕ} (w : Trace k h n b s) :
    1 ≤ b ∧ b ≤ k ∧ s ≤ h := by
  cases w with
  | start hk => omega
  | step _ a b c _ => exact ⟨a,b,c⟩

theorem even_bound {k h b s : ℕ} (l : ℕ)
    (w : Trace k h (2*l) b s) :
    (b+s)%2 = 1 ∧ b+s ≤ 1+2*(l*h) ∧ b+s ≤ 1+2*(l*(k-1)) := by
  induction l generalizing b s with
  | zero =>
    rw [Nat.mul_zero] at w
    cases w
    simp
  | succ l ih =>
    rw [Nat.mul_succ] at w
    cases w with
    | step u _ _ _ e =>
      have hv := u.valid
      cases u with
      | step v _ _ _ f =>
        have h' := ih v
        have v' := v.valid
        rw [Nat.succ_mul l h, Nat.succ_mul l (k-1)]
        omega

theorem first_phase {k h l d : ℕ} (a : 2*d+1 ≤ k) (b : d ≤ l*h) :
    Trace k h (2*l) (2*d+1) 0 := by
  induction l generalizing d with
  | zero =>
    simp only [Nat.zero_mul] at b
    have : d = 0 := by omega
    subst d
    simp only [Nat.mul_zero, Nat.zero_add]
    exact .start (by omega)
  | succ l ih =>
    rw [Nat.succ_mul] at b
    let j := min d (l*h)
    have v := ih (d := j) (by unfold j; omega) (by unfold j; omega)
    have u : Trace k h (2*l+1) (k-d-j) (d-j) :=
      .step v (by unfold j; omega) (by omega) (by unfold j; omega)
        (by unfold j; omega)
    rw [Nat.mul_succ]
    exact .step u (by omega) a (by omega) (by unfold j; omega)

theorem second_phase {k h l d : ℕ} (hk : 1 ≤ k) (a : 2*d ≤ h) (b : d ≤ l*(k-1)) :
    Trace k h (2*l) 1 (2*d) := by
  induction l generalizing d with
  | zero =>
    simp only [Nat.zero_mul] at b
    have : d = 0 := by omega
    subst d
    simp only [Nat.mul_zero]
    exact .start hk
  | succ l ih =>
    rw [Nat.succ_mul] at b
    let j := min d (l*(k-1))
    have v := ih (d := j) (by unfold j; omega) (by unfold j; omega)
    have u : Trace k h (2*l+1) (k-(d-j)) (d+j) :=
      .step v (by unfold j; omega) (by omega) (by unfold j; omega)
        (by unfold j; omega)
    rw [Nat.mul_succ]
    exact .step u (by omega) hk a (by unfold j; omega)

/-- Exact endpoint test in the count model, including a trace in each
feasible case. Realization of these traces in a graph is separate. -/
theorem endpoints_iff {k h : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    (Trace k h (2*l) k 0 ∨ Trace k h (2*l) 1 h) ↔
    (k%2=1 ∧ k-1 ≤ 2*(l*h)) ∨ (h%2=0 ∧ h ≤ 2*(l*(k-1))) := by
  constructor
  · rintro (v | v) <;> have hv := even_bound l v <;> omega
  · rintro (v | v)
    · left
      have e : k = 2*(k/2)+1 := by omega
      have w := first_phase (k := k) (l := l) (h := h)
        (d := k/2) (by omega) (by omega)
      rwa [← e] at w
    · right
      have e : h = 2*(h/2) := by omega
      have w := second_phase (l := l) (h := h) (d := h/2) hk (by omega) (by omega)
      rwa [← e] at w

#print axioms layer_bound
#print axioms endpoints_iff

end AnnularTrace
