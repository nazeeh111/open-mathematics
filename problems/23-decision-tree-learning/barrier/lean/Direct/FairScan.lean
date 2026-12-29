import Barrier.Cube

/-!
A scan of one block. Positions have alternating colors. Only probes of
the opposite color are charged. A result of none means that the first
change beyond the limit has been detected and the computation stops.
The projection to the list of hit colors is used only in the proof.
-/

namespace Direct.Omission
set_option maxHeartbeats 1200000

structure Trace where
  value : Option Bool
  probes : ℕ

def plus (t : Trace) : Trace := ⟨t.value, t.probes + 1⟩

def scan (cap : ℕ) (s c : Bool) : List Bool → Trace
  | [] => ⟨some s, 0⟩
  | present :: tail =>
    if s = c then scan cap s (!c) tail
    else if present then
      match cap with
      | 0 => ⟨none, 1⟩
      | q+1 => plus (scan q c (!c) tail)
    else plus (scan cap s (!c) tail)

def word (c : Bool) : List Bool → List Bool
  | [] => []
  | x :: l => if x then c :: word (!c) l else word (!c) l

def tick (s c : Bool) : ℕ := if s = c then 0 else 1

def changes (s : Bool) : List Bool → ℕ
  | [] => 0
  | x :: l => tick s x + changes x l

def inside : List Bool → ℕ
  | [] => 0
  | x :: l => changes x l

def last (s : Bool) : List Bool → Bool
  | [] => s
  | x :: l => last x l

theorem tick_le (s c : Bool) : tick s c ≤ 1 := by
  unfold tick
  split <;> decide

theorem interval (s : Bool) (w : List Bool) :
    inside w ≤ changes s w ∧ changes s w ≤ inside w + 1 := by
  cases w with
  | nil => simp [inside, changes]
  | cons x l =>
    have h := tick_le s x
    simp only [inside, changes]
    omega

theorem cost (l : List Bool) (q : ℕ) (s c : Bool) :
    2 * (scan q s c l).probes ≤ l.length + q + 1 + tick s c := by
  induction l generalizing q s c with
  | nil => simp [scan]
  | cons x l ih =>
    rw [scan.eq_def, List.length_cons]
    dsimp only
    by_cases h : s = c
    · subst s
      have a := ih q c (!c)
      have b := tick_le c (!c)
      rw [if_pos rfl]
      omega
    rw [if_neg h, show tick s c = 1 by simp [tick,h]]
    have b : tick s (!c) = 0 := by cases s <;> cases c <;> simp_all [tick]
    cases x with
    | false =>
      have a := ih q s (!c)
      simp only [Bool.false_eq_true, ↓reduceIte,plus]
      omega
    | true =>
      cases q with
      | zero => simp
      | succ q =>
        have a := ih q c (!c)
        have z := tick_le c (!c)
        simp only [↓reduceIte, plus]
        omega

theorem formula (l : List Bool) (q : ℕ) (s c : Bool) :
    (scan q s c l).value =
      if changes s (word c l) ≤ q then some (last s (word c l)) else none := by
  induction l generalizing q s c with
  | nil => simp [scan,word,changes,last]
  | cons x l ih =>
    by_cases h : s = c
    · subst s
      cases x <;> simp [word,scan,ih,changes,tick,last]
    cases x with
    | false => simp [scan,h,plus,word,ih]
    | true =>
      cases q with
      | zero => simp [scan,h,word,changes,tick]
      | succ q =>
        have e : 1 + changes c (word (!c) l) ≤ q+1 ↔
            changes c (word (!c) l) ≤ q := by omega
        simp [scan,h,plus,word,ih,changes,tick,last,e]

theorem overshoot {l : List Bool} {q : ℕ} (s c : Bool)
    (h : q < inside (word c l)) : (scan q s c l).value = none := by
  rw [formula,if_neg (not_le_of_gt (lt_of_lt_of_le h (interval s _).1))]

theorem finish {l : List Bool} {q : ℕ} (s c : Bool)
    (h : inside (word c l) < q) : (scan q s c l).value = some (last s (word c l)) := by
  rw [formula,if_pos (le_trans (interval s _).2 h)]

end Direct.Omission
