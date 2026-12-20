import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Rational estimates for two successive positions of a group of eight.
The type stores the numerical ranges of the local data. Realization of
these ranges and the two-cell comparison are separate inputs in the paper.
-/

namespace IrvingLeather.Groups
set_option maxHeartbeats 1600000

def R : ℚ := 195472 / 71824
def b : ℚ := 10320 / 71824
def g (t : ℚ) := R*t - t^2/2
def cap : ℚ := 21/100

structure Cell where
  x : ℚ
  bad : Bool
  lo : 0 ≤ x
  hi : x ≤ 1
  alt : x < 1 → x ≤ 254/268
  loss : bad = true → x ≤ 248/268

def z (x : ℚ) := 1-x^2
def part (a : Cell) := if a.bad then b else 3/40*z a.x
def beta (a c : Cell) :=
  if a.bad || c.bad then part a + part c else (z a.x + z c.x)/2
def w (a c : Cell) := min cap (beta a c)
def q (a : Cell) :=
  if a.bad then b else min cap (min (z a.x/2) (b + 3/40*z a.x))

def pure (x : ℚ) := (1-x^4)/4
def sparse (x : ℚ) := 1-x-3/2*(1-x)^2
def ell (x : ℚ) := max (pure x) (1-x-11/10*(1-x)^2)

lemma g_step {x y : ℚ} (xy : x ≤ y) (yc : y ≤ cap) :
    g x + 5/2*(y-x) ≤ g y := by
  have h : 0 ≤ R - (x+y)/2 - 5/2 := by
    unfold R
    unfold cap at yc
    linarith only [xy,yc]
  unfold g
  linarith only [mul_nonneg (sub_nonneg.mpr xy) h]

lemma g_mono {x y : ℚ} (xy : x ≤ y) (yc : y ≤ cap) : g x ≤ g y := by
  linarith only [g_step xy yc,xy]

lemma g_line {x : ℚ} (hx : 0 ≤ x) (xc : x ≤ cap) : 13/5*x ≤ g x := by
  have h : 0 ≤ R - x/2 - 13/5 := by
    unfold R
    unfold cap at xc
    linarith only [xc]
  unfold g
  linarith only [mul_nonneg hx h]

lemma g_b : 38/100 ≤ g b := by norm_num [b,R,g]
lemma g_cap : 549/1000 ≤ g cap := by norm_num [cap,R,g]
lemma bc : b ≤ cap := by norm_num [b,cap]
lemma bp : 0 ≤ b := by norm_num [b]
lemma cp : 0 ≤ cap := bp.trans bc

lemma pos_z (a : Cell) : 0 ≤ z a.x := by
  unfold z
  linarith only [mul_nonneg (sub_nonneg.mpr a.hi) (show 0 ≤ 1+a.x by linarith only [a.lo])]

lemma changed (a : Cell) (h : a.x < 1) : 1/10 ≤ z a.x := by
  unfold z
  linarith only [mul_nonneg (sub_nonneg.mpr (a.alt h))
    (show 0 ≤ 254/268+a.x by linarith only [a.lo])]

lemma q0 (a : Cell) : 0 ≤ q a := by
  unfold q
  split
  · exact bp
  · exact le_min cp (le_min (by linarith only [pos_z a]) (by linarith only [pos_z a,bp]))

lemma qc (a : Cell) : q a ≤ cap := by
  unfold q
  split
  · exact bc
  · exact min_le_left _ _

lemma w_symm (a c : Cell) : w a c = w c a := by
  simp only [w,beta,Bool.or_comm c.bad a.bad, add_comm (part c) (part a),
    add_comm (z c.x) (z a.x)]

lemma qw (a c : Cell) : q a ≤ w a c := by
  apply le_min (qc a)
  cases ha : a.bad <;> cases hc : c.bad <;> simp [q,beta,part,ha,hc]
  · exact Or.inr (Or.inl (by linarith only [pos_z c]))
  · exact Or.inr (Or.inr (le_of_eq (add_comm _ _)))
  · linarith only [pos_z c]
  · exact bp

lemma wc (a c : Cell) : w a c ≤ cap := min_le_left _ _
lemma wb (a c : Cell) : w a c ≤ beta a c := min_le_right _ _
lemma w0 (a c : Cell) : 0 ≤ w a c := (q0 a).trans (qw a c)
lemma gw (a c : Cell) : g (q a) ≤ g (w a c) := g_mono (qw a c) (wc a c)
lemma gw0 (a c : Cell) : 0 ≤ g (w a c) := by
  linarith only [g_line (w0 a c) (wc a c),w0 a c]

lemma bw (a c : Cell) (ha : a.bad = true) : b ≤ w a c := by
  have := qw a c
  simpa only [q,ha,if_true] using this

lemma q_or (a : Cell) : b ≤ q a ∨ q a = z a.x/2 := by
  by_cases h : b ≤ q a
  · exact Or.inl h
  have hh := lt_of_not_ge h
  right
  unfold q at hh ⊢
  cases ha : a.bad
  · simp only [ha,Bool.false_eq_true,if_false] at hh ⊢
    have aux : z a.x/2 < b := by
      by_contra! nn
      exact not_le_of_gt hh (le_min bc (le_min nn (by linarith only [pos_z a])))
    rw [min_eq_left (show z a.x/2 ≤ b+3/40*z a.x by linarith only [pos_z a,aux])]
    exact min_eq_right (aux.le.trans bc)
  · simp [ha] at hh

lemma w_min (a c : Cell) : min b (z a.x/2) ≤ w a c := by
  apply le_trans _ (qw a c)
  rcases q_or a with h|h
  · exact (min_le_left _ _).trans h
  · rw [h]
    exact min_le_right _ _

lemma ell_max (x : ℚ) : ell x ≤ 1/4 := by
  apply max_le
  · unfold pure
    linarith only [sq_nonneg (x^2)]
  · linarith only [sq_nonneg (x - 1/2),sq_nonneg (1-x)]

lemma ell_quad (a : Cell) : ell a.x ≤ z a.x/2 - 3/20*(z a.x)^2 := by
  apply max_le
  · unfold pure z
    linarith only [sq_nonneg (1-a.x^2)]
  · have h : 0 ≤ 4-(1+a.x)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr a.hi) (show 0 ≤ 3+a.x by linarith only [a.lo])]
    unfold z
    linarith only [mul_nonneg (sq_nonneg (1-a.x)) h]

lemma ell_half (a : Cell) : ell a.x ≤ z a.x/2 := by
  linarith only [ell_quad a,sq_nonneg (z a.x)]

lemma ell_line (a : Cell) : ell a.x ≤ 168/1000 + 3/20*z a.x := by
  rcases le_total (z a.x) (55/100) with h|h
  · linarith only [ell_quad a,sq_nonneg (z a.x-55/100),h]
  · linarith only [ell_max a.x,h]

#print axioms w_min
#print axioms ell_line
end IrvingLeather.Groups
