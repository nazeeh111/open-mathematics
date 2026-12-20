import Direct.PeakForecast

/-! Locating a false claim by bisection in both comparisons used in ordinary evaluation. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Contest

/-- Each node records the two reported numbers. The first claimant must
upper bound the actual value at a terminal. The second must lower bound it.
For comparing two signal transcripts both reports should be exact. -/
inductive Test where
  | terminal (x y actual : ℤ)
  | branch (x y : ℤ) (l r : Test)

namespace Test

def a : Test → ℤ
  | .terminal x _ _ | .branch x _ _ _ => x

def b : Test → ℤ
  | .terminal _ y _ | .branch _ y _ _ => y

def leftValid : Test → Prop
  | .terminal x _ v => v ≤ x
  | .branch x _ l r => x = l.a+r.a ∧ l.leftValid ∧ r.leftValid

def rightValid : Test → Prop
  | .terminal _ y v => y ≤ v
  | .branch _ y l r => y = l.b+r.b ∧ l.rightValid ∧ r.rightValid

/-- Output true to remove the first claim. The procedure sees the actual
value at only the terminal it visits. It can also stop at a bad addition. -/
def dropLeft : Test → Bool
  | .terminal x _ v => decide (x < v)
  | .branch x y l r =>
    if x ≠ l.a+r.a then true else
    if y ≠ l.b+r.b then false else
    if l.a < l.b then dropLeft l else dropLeft r

theorem safe (t : Test) (gap : t.a < t.b) :
    (t.leftValid → t.dropLeft = false) ∧ (t.rightValid → t.dropLeft = true) := by
  induction t with
  | terminal x y v =>
    simp only [a,b] at gap
    simp only [leftValid,rightValid,dropLeft,decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  | branch x y l r hl hr =>
    simp only [a,b] at gap
    simp only [leftValid,rightValid,dropLeft]
    split
    · simp_all
    split
    · simp_all
    split
    · rename_i h
      exact ⟨fun p => (hl h).1 p.2.1,fun p => (hl h).2 p.2.1⟩
    have h : r.a < r.b := by omega
    exact ⟨fun p => (hr h).1 p.2.2,fun p => (hr h).2 p.2.2⟩

def length : Test → ℕ
  | .terminal _ _ _ => 0
  | .branch x y l r =>
    if x ≠ l.a+r.a ∨ y ≠ l.b+r.b then 0 else
    1 + if l.a < l.b then length l else length r

def levels : Test → ℕ
  | .terminal _ _ _ => 0
  | .branch _ _ l r => max l.levels r.levels + 1

theorem reads (t : Test) : t.length ≤ t.levels := by
  induction t with
  | terminal => exact le_rfl
  | branch _ _ _ _ a b =>
    rw [length,levels]
    split_ifs <;> omega

end Test

variable {I : Type}

def distance (S : Finset I) (x y : I → Bool) : ℕ :=
  (S.filter fun i => x i ≠ y i).card

/-- A terminal for routing can read the chosen block, even when both
error directories lie. Use the first ideal word's actual error as value. -/
theorem routing (S : Finset I) (x y raw : I → Bool) :
    (distance S x y : ℤ) - distance S raw y ≤ distance S x raw := by
  have e : (S.filter fun i => x i ≠ y i) ⊆
      (S.filter fun i => x i ≠ raw i) ∪ (S.filter fun i => raw i ≠ y i) := by
    intro i h
    obtain ⟨m,n⟩ := mem_filter.mp h
    by_cases a : x i = raw i
    · exact mem_union_right _ (mem_filter.mpr ⟨m,fun u => n (a.trans u)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨m,a⟩)
  have l := (card_le_card e).trans (card_union_le _ _)
  unfold distance
  omega

/-- Two salts from the same player do not call for a mutual rank test.
Continue only while distinct identities remain. -/
theorem rank_conflict {x y : ℕ} (h : ℕ → Prop) (hi : h x)
    (low : ∀ a ≤ y, ¬h a) : y < x := by
  exact lt_of_not_ge fun le => low x le hi

theorem unique {x y : ℕ} (h g : ℕ → Prop)
    (a : h x) (b : g y) (l : ∀ v ≤ y, ¬h v) (r : ∀ v ≤ x, ¬g v) : False :=
  Nat.lt_asymm (rank_conflict h a l) (rank_conflict g b r)

end Contest

end Direct.Peak
