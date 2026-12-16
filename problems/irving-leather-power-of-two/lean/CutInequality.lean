import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width-three estimates and changes at a four-swap cut

All variables in the unweighted link estimates count incidences. The
polynomial at a two-unit advance is treated over an integer
arguments. This file is separate
from Marked/CutTests.lean, which checks the four-person groups and tables.
-/

namespace IrvingLeather.Change

set_option maxHeartbeats 400000

/-- A row of a consecutive neighborhood of length l. -/
theorem row (l : ℕ) :
    l = min l 1 + (l-1) ∧ l = min l 2 + (l-2) ∧
    3*min l 2 ≤ 5 + min l 1 := by omega

/-- The correction paid by a link of two adjacent chain elements. -/
theorem window (s d : ℕ) (size : s ≤ 6)
    (saturated : s = 6 → 3 ≤ d) :
    3*s ≤ 15 + d := by omega

theorem last_window (s d e : ℕ) (size : s ≤ 6)
    (nz : 0 < s → 1 ≤ d ∧ 1 ≤ e)
    (saturated : s = 6 → 3 ≤ d ∧ 3 ≤ e) :
    3*s + 2 ≤ 15 + d + e := by omega

/-- Pair the last triple with both adjacent pairs. Earlier triples each
    use their left pair. -/
def paid : List ℕ → List ℕ → Prop
  | [], _ => False
  | [s], [d,e] => s ≤ 6 ∧ (0 < s → 1 ≤ d ∧ 1 ≤ e) ∧
      (s = 6 → 3 ≤ d ∧ 3 ≤ e)
  | s :: t :: ss, d :: ds => s ≤ 6 ∧ (0 < s → 1 ≤ d) ∧
      (s = 6 → 3 ≤ d) ∧ paid (t :: ss) ds
  | _, _ => False

theorem windows (ss ds : List ℕ) (h : paid ss ds) :
    3 * ss.sum + 2 ≤ 15 * ss.length + ds.sum := by
  induction ss generalizing ds with
  | nil => simp [paid] at h
  | cons s ss ih =>
    cases ss with
    | nil =>
      match ds with
      | [] => simp [paid] at h
      | [_] => simp [paid] at h
      | [d,e] =>
        simp only [paid] at h
        have z := last_window s d e h.1 h.2.1 h.2.2
        simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
        omega
      | _ :: _ :: _ :: _ => simp [paid] at h
    | cons t ts =>
      cases ds with
      | nil => simp [paid] at h
      | cons d ds =>
        simp only [paid] at h
        have a := window s d h.1 h.2.2.1
        have b := ih ds h.2.2.2
        simp only [List.sum_cons, List.length_cons] at b ⊢
        omega

/-- A two-element chain has link of size at most ten. -/
theorem chain_two (m t d : ℕ) (hm : 7 ≤ m) (ht : t + 2 ≤ m)
    (cap : t ≤ 10) (nz : 0 < t → 1 ≤ d) :
    1 ≤ 3*(m-2-t)+d ∧ (13 ≤ m → 2 ≤ 3*(m-2-t)+d) := by omega

theorem chain_one (m : ℕ) (hm : 7 ≤ m) :
    2*(m-1)+15+2 ≤ 5*(m-1) := by omega

/-- Adding the three chain estimates to the two interval incidence counts.
    r1, r2, t, s and d are totals over the three chains. The final hypothesis
    is the sum of their separate bounds after clearing thirds. -/
theorem link_count (m u v r1 r2 t s d b gain : ℕ)
    (pairs : 2*u = r1+t) (triples : 2*u = r2+s)
    (proj : 3*v ≤ u+b) (deficit : d+b=t)
    (chains : 3*r2+3*s+90+gain ≤ 25*m+r1+d) :
    v ≤ u ∧ 3*(1+m+u+v)+87+gain ≤ 28*m := by omega

/-- The two possible savings in the chain estimate. -/
theorem link_total (m u v gain : ℕ)
    (base : 3*(1+m+u+v)+87+gain ≤ 28*m)
    (g : 3 ≤ gain) (g' : 13 ≤ m → 6 ≤ gain) :
    1+m+u+v ≤ (28*m)/3 - (if 13 ≤ m then 31 else 30) := by
  split <;> omega

/-- Uniform cost bound for a mark link without a second full triple. -/
theorem mark (h l b : ℕ) (small : l ≤ h) (groups : l ≤ 3)
    (noPairs : h ≤ 1 → b = 0)
    (two : 2 ≤ h → 2*b+4 ≤ 3*h)
    (oneMin : l = 3 → 2*b+7 ≤ 3*h) :
    l+b ≤ 3*h/2 := by omega

def phi (z a b : ℤ) := z*(a+b)-a*b

/-- A direct advance, including the mixed term and the new potential. -/
theorem advance (t z a b s : ℤ) (hz : z = t^2-1) :
    t^2*s + s*b + phi z (a+s) b - phi z a b = (2*t^2-1)*s := by
  unfold phi
  rw [hz]
  ring

theorem mixed_zero (z a f : ℤ) (ha : 0 ≤ a) (hf : f ≤ z) :
    a*f ≤ phi z a 0 := by
  unfold phi
  nlinarith

theorem small_pair (z x a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sa : a ≤ z) (sb : b ≤ z) (sz : 2*x ≤ z) :
    x*(a+b) ≤ phi z a b := by
  unfold phi
  nlinarith [mul_nonneg ha (sub_nonneg.mpr sb),
    mul_nonneg hb (sub_nonneg.mpr sa),mul_nonneg (sub_nonneg.mpr sz) (add_nonneg ha hb)]

theorem large_pair (z x a b : ℤ) (hx : 0 ≤ x) (ha : z ≤ a)
    (cap : a ≤ 2*z) (sb : b ≤ z) (sz : 2*x ≤ z) :
    x*a ≤ phi z a b := by
  unfold phi
  have hz : 0 ≤ z := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr sb),
    mul_nonneg hx (sub_nonneg.mpr cap),mul_nonneg (sub_nonneg.mpr sz) hz]

/-- The whole unweighted computation telescopes. The first and second
    projections of an entry are cost and charged polynomial at x=1.
    This also allows a final exterior step. -/
def charged (start : ℕ) : List (ℕ × ℕ) → ℕ → Prop
  | [], stop => stop = start
  | (c,w) :: rest, stop => 4*w ≤ 4*start + 21*c ∧ charged w rest stop

theorem telescope (steps : List (ℕ × ℕ)) (start stop : ℕ)
    (ok : charged start steps stop) :
    4*stop ≤ 4*start + 21*(steps.map Prod.fst).sum := by
  induction steps generalizing start with
  | nil =>
    simp only [charged] at ok
    simp [ok]
  | cons f rest ih =>
    obtain ⟨c,w⟩ := f
    simp only [charged] at ok
    have h := ih w ok.2
    simp only [List.map_cons, List.sum_cons]
    omega

theorem end_cost (steps : List (ℕ × ℕ)) (stop : ℕ)
    (ok : charged 16 steps stop) (h : (steps.map Prod.fst).sum ≤ 48) :
    stop ≤ 268 ∧ ((steps.map Prod.fst).sum < 48 → stop ≤ 262) := by
  have := telescope steps 16 stop ok
  omega

#print axioms row
#print axioms windows
#print axioms chain_two
#print axioms chain_one
#print axioms link_count
#print axioms link_total
#print axioms mark
#print axioms advance
#print axioms mixed_zero
#print axioms small_pair
#print axioms large_pair
#print axioms telescope
#print axioms end_cost
end IrvingLeather.Change
