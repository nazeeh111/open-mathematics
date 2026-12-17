import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-swap advances and the simultaneous inequalities

The first part compares two recursions for masks of retained positions.
A step has two positions. In the longer form one intermediate rotation
on four men is available. Lists are read with the latest advance first.
The second part formalizes the width arithmetic and the potential update.
The recursions and their interpretation as weighted antichains are
separate questions. This file proves the identity of the recursions.
-/

noncomputable section
namespace IrvingLeather.Contact

set_option maxHeartbeats 600000
open Finset

abbrev Mask (m : ℕ) := Finset (Fin m)

structure Step (m : ℕ) where
  pair : Mask m
  two : pair.card = 2
  long : Bool

variable {m : ℕ}

def bonus (s : Step m) (x : ℝ) := if s.long then x else 0

def weight (s : Step m) (x : ℝ) :=
  ((1+x)^2-1+bonus s x) / (1+x)^2

def cap (s : Step m) (x : ℝ) :=
  (if s.long then (2 : ℝ) else 1) * (1 - 1/(1+x)^2)

def original (x : ℝ) : List (Step m) → Mask m → ℝ
  | [], u => (1+x)^u.card
  | s :: ss, u =>
    if s.pair ⊆ u then
      original x ss u + ((1+x)^2-1+bonus s x)*original x ss (u \ s.pair)
    else (1+x)^(u ∩ s.pair).card * original x ss (u \ s.pair)

def reduced (w : Step m → ℝ) : List (Step m) → Mask m → ℝ
  | [], _ => 1
  | s :: ss, u =>
    if s.pair ⊆ u then reduced w ss u + w s * reduced w ss (u \ s.pair)
    else reduced w ss (u \ s.pair)

theorem divide (x : ℝ) (hx : 0 ≤ x) (ss : List (Step m)) (u : Mask m) :
    original x ss u =
      (1+x)^u.card * reduced (fun s => weight s x) ss u := by
  induction ss generalizing u with
  | nil => simp [original,reduced]
  | cons s ss ih =>
    rw [original, reduced]
    by_cases h : s.pair ⊆ u
    · rw [if_pos h, if_pos h, ih, ih]
      have hc : u.card = 2 + (u \ s.pair).card := by
        have e := card_sdiff_add_card_inter u s.pair
        rw [inter_eq_right.mpr h,s.two] at e
        omega
      have ht : 1+x ≠ 0 := by linarith
      rw [hc, pow_add]
      unfold weight
      field_simp
      ring
    · rw [if_neg h, if_neg h, ih, ← mul_assoc, ← pow_add]
      have e : (u ∩ s.pair).card + (u \ s.pair).card = u.card := by
        rw [add_comm, card_sdiff_add_card_inter]
      rw [e]

theorem bounds (x : ℝ) (hx : 0 ≤ x) (s : Step m) :
    0 ≤ weight s x ∧ weight s x ≤ cap s x := by
  have h : 0 < (1+x)^2 := by nlinarith [sq_nonneg x]
  unfold weight cap bonus
  split
  · constructor
    · apply div_nonneg _ h.le
      nlinarith [sq_nonneg x]
    · field_simp
      apply (div_le_div_iff_of_pos_right h).mpr
      nlinarith [sq_nonneg x]
  · constructor
    · apply div_nonneg _ h.le
      nlinarith [sq_nonneg x]
    · field_simp


theorem cmp (w v : Step m → ℝ) (h : ∀ s, 0 ≤ w s ∧ w s ≤ v s)
    (ss : List (Step m)) (u : Mask m) :
    0 ≤ reduced w ss u ∧ reduced w ss u ≤ reduced v ss u := by
  induction ss generalizing u with
  | nil => simp [reduced]
  | cons s ss ih =>
    rw [reduced, reduced]
    split
    · obtain ⟨ha,hb⟩ := ih (u \ s.pair)
      obtain ⟨hc,hd⟩ := ih u
      exact ⟨add_nonneg hc (mul_nonneg (h s).1 ha),
        add_le_add hd (mul_le_mul (h s).2 hb ha ((h s).1.trans (h s).2))⟩
    · exact ih _

theorem full (x : ℝ) (hx : 0 ≤ x) (ss : List (Step m)) :
    original x ss univ ≤
      (1+x)^m * reduced (fun s => cap s x) ss univ := by
  rw [divide x hx, card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (cmp _ _ (bounds x hx) ss univ).2
    (pow_nonneg (by linarith) _)

/-- Identities per interval of incomparable members of a chain. -/
theorem row (l : ℕ) :
    l = min 4 l + (l-4) ∧
    (l-2) + min 2 l = min 4 l + (l-4) ∧
    min 4 l ≤ 2*min 2 l ∧ l ≤ 2 + (l-2) := by omega

theorem five (h p r e : ℕ) (size : h = p+r) (limit : h ≤ 20)
    (large : 2 ≤ p) (intervals : e ≤ 2*r + 2*(p-2)) :
    5*e ≤ 9*h := by omega

theorem widthThree (n u v r₂ r₄ t₃ t₅ : ℕ) (many : 16 ≤ n)
    (pairs : 2*u = r₄+t₅) (rows : r₄ ≤ 2*r₂)
    (links : t₃+r₂ = r₄+t₅) (cap₅ : t₅ ≤ 12*(n-12))
    (cap₄ : r₄ ≤ 8*n) (triples : 15*v ≤ 10*u+9*t₃) :
    u ≤ 10*n-72 ∧ 15*v ≤ 19*u+54*(n-12) := by omega

def H (a b : ℝ) := 8*(a+b)-a*b-48
def K (q : ℝ) := q*(1+8*q)

theorem cost (q a b c : ℝ) :
    q*c*(1+q*b) + q^2*(H (a+c) b-H a b) = c*K q := by
  unfold H K
  ring

theorem crosses (d L e : ℝ) (hd : 3/4 ≤ d) (he : 0 ≤ e)
    (test : 4*L ≤ 7*e) :
    (d+d^2)*d*L ≤ (d+d^2)^2*e := by
  have hq : 0 ≤ d+d^2 := by nlinarith
  have a : d*L ≤ (d+d^2)*e := by
    have b : 0 ≤ d+d^2-7*d/4 := by nlinarith
    nlinarith [mul_nonneg b he,mul_nonneg (sub_nonneg.mpr test) (show 0 ≤ d by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left a hq]

theorem advance (q a b c z z' p y : ℝ)
    (old : z+q^2*p ≤ y) (att : H a b ≤ p)
    (inc : z'-z ≤ q*c*(1+q*b)) :
    z'+q^2*H (a+c) b ≤ y+c*K q := by
  linarith only [cost q a b c,old,inc,mul_le_mul_of_nonneg_left att (sq_nonneg q)]

theorem reserve (q b c n z z' y : ℝ) (hb : b ≤ 3) (hc : 0 ≤ c)
    (old : z ≤ y+5*q^2*max (8-n) 0)
    (inc : z'-z ≤ q*c*(1+q*b)) :
    z' ≤ y+c*K q+5*q^2*max (8-(n+c)) 0 := by
  have h : max (8-n) 0 - c ≤ max (8-(n+c)) 0 := by
    rcases le_total 0 (8-n) with h|h
    · rw [max_eq_left h]
      linarith [le_max_left (8-(n+c)) (0:ℝ)]
    · rw [max_eq_right h]
      linarith [le_max_right (8-(n+c)) (0:ℝ)]
  unfold K
  linarith only [old,inc,mul_le_mul_of_nonneg_left h (sq_nonneg q),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg q) hc)]

#print axioms full
#print axioms widthThree
#print axioms crosses
#print axioms advance
#print axioms reserve
end IrvingLeather.Contact
