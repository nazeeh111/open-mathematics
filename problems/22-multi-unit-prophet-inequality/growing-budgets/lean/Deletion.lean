import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A binary tree of live decisions. A leaf carries either no further
decisions or the length and assigned deletion mass of a forced run.
The parameter u is the conditional probability that the skipped
rejection has not yet occurred.
-/
namespace Prophet58.Deletion
noncomputable section

def yes (_α d u : ℝ) : ℝ := (u - min u d) / (1 - min u d)
def no (α d u : ℝ) : ℝ :=
  (u - min u d) * (1 - α / (1 - min u d)) / (1 - α)

theorem updates {α d u : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hd : 0 ≤ d) (hd1 : d ≤ 1 - α) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ yes α d u ∧ yes α d u ≤ 1 ∧ 0 ≤ no α d u ∧ no α d u ≤ 1 ∧
    α * yes α d u + (1 - α) * no α d u = u - min u d := by
  have hs := le_min hu hd
  have hs1 : min u d ≤ 1 - α := le_trans (min_le_right _ _) hd1
  have hsu := min_le_left u d
  have h1 : 0 < 1 - min u d := by linarith
  have h2 : 0 < 1 - α := by linarith
  have h3 : 0 ≤ 1 - α / (1 - min u d) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ h1).mpr (by linarith)
  have h4 : 0 ≤ u - min u d := sub_nonneg.mpr hsu
  unfold yes no
  refine ⟨div_nonneg h4 h1.le, (div_le_iff₀ h1).mpr (by linarith),
    div_nonneg (mul_nonneg h4 h3) h2.le, (div_le_iff₀ h2).mpr ?_, ?_⟩
  · have p : α ≤ α / (1 - min u d) := by
      apply (le_div_iff₀ h1).mpr
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (show u - min u d ≤ 1 by linarith) h3)
      (by linarith)
  · field_simp
    ring

def chi (m α d u : ℝ) := m*d*(u-d)/((1-d)*(1-α))

theorem innovations {α d u : ℝ} (m B : ℝ) (ha : 0 < α) (ha1 : α < 1)
    (hd1 : d ≤ 1 - α) (h : d < u) :
    let X := B - m*u
    let drift := m*d - (1-α)
    (B - m * yes α d u = X + drift + (1 - chi m α d u)*(1-α)) ∧
    (B - 1 - m * no α d u = X + drift + (1 - chi m α d u)*(0-α)) := by
  have h1 : 0 < 1 - d := by linarith
  have h2 : 0 < 1 - α := by linarith
  simp only [yes, no, chi, min_eq_right h.le]
  constructor <;> field_simp <;> ring

inductive Tree
  | empty
  | forced (length mass : ℝ)
  | live (α d : ℝ) (take reject : Tree)

namespace Tree

def admissible : Tree → Prop
  | empty => True
  | forced l b => 1 ≤ l ∧ 0 ≤ b ∧ b ≤ l
  | live α d a r =>
    0 < α ∧ α < 1 ∧ 0 ≤ d ∧ d ≤ 1-α ∧ a.admissible ∧ r.admissible

def budget : Tree → ℝ
  | empty => 0
  | forced _ b => b
  | live α _ a r => α * a.budget + (1-α) * r.budget

def shortage : Tree → ℝ → ℝ
  | empty, _ => 0
  | forced _ _, u => u
  | live α d a r, u =>
    α * a.shortage (yes α d u) + (1-α) * r.shortage (no α d u)

def stopped : Tree → ℝ → ℝ
  | empty, _ => 0
  | forced _ _, u => u
  | live α d a r, u =>
    if u ≤ d then 0 else
      α * a.stopped (yes α d u) + (1-α) * r.stopped (no α d u)

def target : Tree → ℝ → ℝ
  | empty, _ => 0
  | forced l b, q => (l-b)*q
  | live α d a r, q => min ((1-d)*q) α + α*a.target q + (1-α)*r.target q

def coverage : Tree → ℝ → ℝ → ℝ
  | empty, _, _ => 0
  | forced l _, u, q => (l-u)*q
  | live α d a r, u, q =>
    min ((1-min u d)*q) α + α*a.coverage (yes α d u) q +
    (1-α)*r.coverage (no α d u) q

theorem stopped_zero (t : Tree) (ht : t.admissible) : t.stopped 0 = 0 := by
  cases t with
  | empty => rfl
  | forced => rfl
  | live α d a r => exact if_pos ht.2.2.1

theorem stopped_eq (t : Tree) (ht : t.admissible) (u : ℝ) :
    t.shortage u = t.stopped u := by
  induction t generalizing u with
  | empty => rfl
  | forced => rfl
  | live α d a r ia ir =>
    obtain ⟨_,_,_,_,ha,hr⟩ := ht
    rw [shortage, stopped, ia ha, ir hr]
    split
    · next h =>
        simp [yes, no, min_eq_left h, a.stopped_zero ha, r.stopped_zero hr]
    · rfl

theorem lower (t : Tree) (ht : t.admissible) (u q : ℝ) (hq : 0 ≤ q) :
    t.target q + (t.budget - t.stopped u) * q ≤ t.coverage u q := by
  rw [← t.stopped_eq ht]
  induction t generalizing u with
  | empty => simp [coverage, target, budget, shortage]
  | forced l b => simp only [coverage, target, budget, shortage]; exact le_of_eq (by ring)
  | live α d a r ia ir =>
    obtain ⟨ha,ha1,_,_,va,vr⟩ := ht
    have h1 := mul_le_mul_of_nonneg_left (ia va (yes α d u)) ha.le
    have h2 := mul_le_mul_of_nonneg_left (ir vr (no α d u)) (sub_nonneg.mpr ha1.le)
    have h3 : min ((1-d)*q) α ≤ min ((1-min u d)*q) α :=
      min_le_min (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) _) hq) le_rfl
    simp only [coverage, target, budget, shortage]
    linarith only [h1,h2,h3]

end Tree

def hinge (m q p v : ℝ) := max ((m-q)*p + q*v - q*(m-1)) 0

theorem hinge_value (m q p v : ℝ) (hm : 0 < m) :
    m * min (q*(1-(1-p+v)/m)) p = m*p - hinge m q p v := by
  have e : m*(q*(1-(1-p+v)/m)) = m*p-((m-q)*p+q*v-q*(m-1)) := by
    field_simp
    ring
  rw [mul_min_of_nonneg _ _ hm.le, e]
  unfold hinge
  rcases le_total ((m-q)*p + q*v - q*(m-1)) 0 with h | h
  · rw [max_eq_right h, min_eq_right (by linarith), sub_zero]
  · rw [max_eq_left h, min_eq_left (by linarith)]

theorem switch {m q p p' v v' : ℝ} (hq : 0 ≤ q) (hm : q ≤ m)
    (hp : p ≤ p') (hv : v ≤ v') :
    hinge m q p v' + hinge m q p' v ≤ hinge m q p v + hinge m q p' v' := by
  have h1 := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hm)
  have h2 := mul_le_mul_of_nonneg_left hv hq
  unfold hinge
  generalize x : (m-q)*p+q*v'-q*(m-1) = a
  generalize y : (m-q)*p'+q*v-q*(m-1) = b
  generalize z : (m-q)*p+q*v-q*(m-1) = c
  generalize w : (m-q)*p'+q*v'-q*(m-1) = e
  have hc := le_max_left c (0:ℝ)
  have he := le_max_left e (0:ℝ)
  have hz := le_max_right c (0:ℝ)
  have hw := le_max_right e (0:ℝ)
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; linarith
  · rw [max_eq_right ha, max_eq_left hb]; linarith
  · rw [max_eq_left ha, max_eq_right hb]; linarith
  · rw [max_eq_left ha, max_eq_left hb]; linarith

#print axioms updates
#print axioms innovations
#print axioms Tree.stopped_eq
#print axioms Tree.lower
#print axioms hinge_value
#print axioms switch
end
end Prophet58.Deletion
