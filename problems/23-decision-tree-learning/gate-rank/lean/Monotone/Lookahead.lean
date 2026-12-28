import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite fair experiments for the lookahead argument. The outcomes
record two conditional probabilities, in the order of the two answers
to a bit avoided by the experiment. There is no equal-depth condition. -/
namespace CubeTree.Lookahead

def mid (x y : ℚ) := (x+y)/2

def gap (φ : ℚ → ℚ) (a b : ℚ) := mid (φ a) (φ b) - φ (mid a b)

def convexGap (φ : ℚ → ℚ) :=
  ∀ a b c d, gap φ (mid a c) (mid b d) ≤ mid (gap φ a b) (gap φ c d)

theorem quadratic (a b : ℚ) :
    gap (fun x => x^2) a b = (a-b)^2/4 := by
  unfold gap mid
  ring

theorem quadraticConvex : convexGap (fun x => x^2) := by
  intro a b c d
  simp only [quadratic]
  unfold mid
  linarith only [sq_nonneg (a-b-c+d)]

inductive Experiment
| stop (p q : ℚ)
| test (l r : Experiment)

namespace Experiment

def av (v : ℚ → ℚ → ℚ) : Experiment → ℚ
| .stop p q => v p q
| .test l r => mid (av v l) (av v r)

def left (t : Experiment) := av (fun p _ => p) t

def right (t : Experiment) := av (fun _ q => q) t

def score (φ : ℚ → ℚ) := av (fun p q => φ (mid p q))

def withBit (φ : ℚ → ℚ) := av (fun p q => mid (φ p) (φ q))

theorem gain (φ : ℚ → ℚ) (t : Experiment) :
    withBit φ t - score φ t = av (gap φ) t := by
  unfold withBit score
  induction t with
  | stop p q => rfl
  | test l r hl hr =>
    simp only [av, ← hl, ← hr]
    unfold mid
    ring

theorem acrossLeaves (φ : ℚ → ℚ) (h : convexGap φ) (t : Experiment) :
    gap φ t.left t.right ≤ av (gap φ) t := by
  induction t with
  | stop p q => exact le_rfl
  | test l r hl hr =>
    refine (h l.left l.right r.left r.right).trans ?_
    change mid _ _ ≤ mid (av (gap φ) l) (av (gap φ) r)
    unfold mid
    linarith only [hl,hr]

/-- The two inequalities for a selected avoiding optimizer. The
experiment with the bit added is feasible both as a final test
and as an initial test followed by the shorter experiment. -/
theorem reserve (φ : ℚ → ℚ) (h : convexGap φ) (t : Experiment)
    (after longer : ℚ) (pre : withBit φ t ≤ after) (post : withBit φ t ≤ longer) :
    score φ t - φ (mid t.left t.right) ≤
        after - mid (φ t.left) (φ t.right) ∧
    gap φ t.left t.right ≤ longer - score φ t := by
  have key := acrossLeaves φ h t
  rw [← gain] at key
  constructor
  · unfold gap at key
    linarith only [pre,key]
  · linarith only [post,key]

end Experiment

/-- Price a weak first query justified by an optimized future score. -/
theorem weakTest (short long after now child g err : ℚ)
    (step : g ≤ long - short) (valid : long ≤ after + err) :
    g - err - (child-now) ≤ (after-child) - (short-now) := by
  linarith only [step, valid]

/-- Pay the frequency choices even if different lists, and other
types of probes, are used on successive tests. -/
theorem frequency (q f loss c r w : ℚ) (c0 : 0 < c) (r0 : 0 ≤ r)
    (w0 : 0 < w) (q0 : 0 ≤ q) (width : 2560*r ≤ w*c)
    (paid : c*f ≤ 40*r*loss) (cap : w*loss ≤ 8*q) :
    8*f ≤ q := by
  apply le_of_mul_le_mul_left _ (mul_pos w0 c0)
  have h := mul_le_mul_of_nonneg_left paid w0.le
  have g := mul_le_mul_of_nonneg_left cap r0
  have k := mul_le_mul_of_nonneg_right width q0
  linarith only [h,g,k]

theorem budget {q f e p : ℚ} (all : q ≤ f+e+p) (few : 8*f ≤ q) :
    7*q ≤ 8*(e+p) := by
  linarith only [all,few]

/-- Abstract the comparison of the two continuations of a bad root.
The expected contribution of masks without private variables is capped
by B. At each retained leaf we gain at least G from a further test. -/
theorem reroot {a b old free newScore B G tol : ℚ}
    (oldMin : mid a b ≤ old) (retain : free ≤ min a b)
    (extend : newScore ≤ free - G + B) (large : B + tol < G) :
    newScore + tol < old := by
  have left := retain.trans (min_le_left _ _)
  have right := retain.trans (min_le_right _ _)
  unfold mid at oldMin
  linarith only [left,right,oldMin,extend,large]

end CubeTree.Lookahead
