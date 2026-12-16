import Assemble

/-!
Lengths and offsets in the physical grid. A slot is measured in aligned
columns. The whole pass is reflected at odd indices.
-/

namespace ThreeRows.Columns
open Lift Transmission Shape

def sums (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sums w i + w i

theorem mono (w : Nat → Nat) {i j} (h : i ≤ j) : sums w i ≤ sums w j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [sums]; omega

theorem in_range {w : Nat → Nat} {n i c} (hi : i < n) (hc : c < w i) :
    sums w i + c < sums w n := by
  have h := mono w hi
  rw [sums] at h
  omega

/-- Invert the offset within a concatenation, for positions in its range. -/
def locate (w : Nat → Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | i+1, k => if k < sums w i then locate w i k else (i,k - sums w i)

theorem found {w : Nat → Nat} {k n} (h : k < sums w n) :
    (locate w n k).1 < n ∧ (locate w n k).2 < w (locate w n k).1 ∧
    sums w (locate w n k).1 + (locate w n k).2 = k := by
  induction n with
  | zero => simp [sums] at h
  | succ n ih =>
    rw [sums] at h
    rw [locate]
    split
    · rename_i b
      exact ⟨Nat.lt_succ_of_lt (ih b).1,(ih b).2⟩
    · dsimp only; omega

theorem locate_sums (w : Nat → Nat) {i n c} (hi : i < n) (hc : c < w i) :
    locate w n (sums w i + c) = (i,c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [locate]
    by_cases h : i < n
    · rw [if_pos (in_range h hc),ih h]
    have : n = i := by omega
    subst n
    rw [if_neg (by omega),show sums w i + c - sums w i = c by omega]

def widths (f : Program) (i s : Nat) := widthAt f s i
def start (f : Program) (i s : Nat) := sums (widths f i) s
def length (f : Program) (i : Nat) := start f i (finish f+1)
def before (f : Program) (i : Nat) := sums (length f) i
def columns (f : Program) := before f f.p

variable {f : Program} {i s k u : Nat}

theorem plus (f : Program) (i s : Nat) :
    start f i (s+1) = start f i s + widthAt f s i := rfl

theorem more (f : Program) (i : Nat) :
    before f (i+1) = before f i + length f i := rfl

def parity (d : Shape) := if d == up then 0 else 1

theorem width_facts (f : Program) (s i : Nat) :
    0 < widthAt f s i ∧
    (style f s = test → 14 ≤ widthAt f s i ∧ widthAt f s i ≤ 16 ∧
      widthAt f s i % 2 = 0) ∧
    (style f s ≠ test → widthAt f s i = 7) ∧
    (parity (style f s) + widthAt f s i - 1) % 2 = lastPage (style f s) := by
  unfold widthAt actual
  cases style f s <;> cases f.tile (testNo s) i <;> decide

theorem width_pos (f : Program) (s i : Nat) : 0 < widthAt f s i :=
  (width_facts f s i).1

theorem first_up (f : Program) : style f 0 = up := by simp [style]
theorem last_down (f : Program) : style f (finish f) = down := by
  simp [style,finish]

theorem next_parity (hs : s < finish f) :
    parity (style f (s+1)) = 1 - lastPage (style f s) := by
  unfold style finish at *
  repeat' first | split | rfl | omega

theorem alignment (f : Program) (i : Nat) (hs : s ≤ finish f) :
    start f i s % 2 = parity (style f s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have fp := width_facts f s i
    have hh := ih (by omega)
    rw [plus,next_parity (show s < finish f by omega)]
    cases h : style f s <;> rw [h] at hh fp <;>
      simp [parity,lastPage] at hh fp ⊢ <;> omega

theorem even_length (f : Program) (i : Nat) : length f i % 2 = 0 := by
  have h := alignment f i (Nat.le_refl (finish f))
  rw [last_down] at h
  have e := (width_facts f (finish f) i).2.2.1 (by rw [last_down]; decide)
  unfold length
  rw [plus,e]
  change start f i (finish f) % 2 = 1 at h
  omega

theorem even_before (f : Program) (i : Nat) : before f i % 2 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [more]
    have := even_length f i
    omega

theorem partial_size (f : Program) (i : Nat) (hk : k ≤ f.tests) :
    7+28*k ≤ start f i (3*k+1) ∧ start f i (3*k+1) ≤ 7+30*k := by
  induction k with
  | zero =>
    have h := (width_facts f 0 i).2.2.1 (by rw [first_up]; decide)
    change 7 ≤ 0 + widthAt f 0 i ∧ 0 + widthAt f 0 i ≤ 7
    omega
  | succ k ih =>
    have h := ih (by omega)
    have a := (width_facts f (3*k+1) i).2.2.1 (by
      unfold style finish; repeat' first | split | decide | omega)
    have b := (width_facts f (3*k+2) i).2.2.1 (by
      unfold style finish; repeat' first | split | decide | omega)
    have c := (width_facts f (3*k+3) i).2.1 (by
      unfold style finish; repeat' first | split | rfl | omega)
    rw [show 3*k.succ+1 = 3*k+3+1 by omega,plus,plus,plus]
    omega

theorem pass_size (f : Program) (i : Nat) :
    28+28*f.tests ≤ length f i ∧ length f i ≤ 28+30*f.tests := by
  have a := (width_facts f (3*f.tests+1) i).2.2.1 (by
    unfold style finish; repeat' first | split | decide | omega)
  have b := (width_facts f (3*f.tests+2) i).2.2.1 (by
    unfold style finish; repeat' first | split | decide | omega)
  have c := (width_facts f (finish f) i).2.2.1 (by rw [last_down]; decide)
  have h := partial_size f i (Nat.le_refl _)
  unfold length
  rw [plus,c,finish,plus,plus]
  omega

theorem column_bounds (f : Program) :
    f.p * (28+28*f.tests) ≤ columns f ∧ columns f ≤ f.p * (28+30*f.tests) := by
  unfold columns
  generalize f.p = n
  induction n with
  | zero => simp [before,sums]
  | succ n ih =>
    rw [more,Nat.succ_mul n (28+28*f.tests),Nat.succ_mul n (28+30*f.tests)]
    have := pass_size f n
    omega

end ThreeRows.Columns
