import ClausePrograms

/-! One-tape nondeterministic machines with a semi-infinite tape.
At time t one fresh bit selects between two instructions. A repeated
instruction represents a deterministic step. Acceptance is tested
at the specified clock. An accepting state can be made absorbing. -/
namespace ThreeRows.Bounded.Tableau
open Bits

inductive Direction
  | left | stay | right

def move : Direction → Nat → Nat
  | .left, i => i-1
  | .stay, i => i
  | .right, i => i+1

structure Instruction (s a : Nat) where
  target : Fin s
  write : Fin a
  way : Direction

structure Machine where
  states : Nat
  alphabet : Nat
  start : Fin states
  initial : Option Bool → Fin alphabet
  step : Fin states → Fin alphabet → Bool → Instruction states alphabet
  final : Fin states → Bool

structure Config (m : Machine) where
  pos : Nat
  state : Fin m.states
  tape : Nat → Fin m.alphabet

namespace Machine

variable (m : Machine)

def beginOn (w : Word) : Config m :=
  ⟨0,m.start,fun i => m.initial w[i]?⟩

def advance (r : Config m) (b : Bool) : Config m :=
  let a := m.step r.state (r.tape r.pos) b
  ⟨move a.way r.pos,a.target,fun j => if j = r.pos then a.write else r.tape j⟩

def run (w : Word) (b : Nat → Bool) : Nat → Config m
  | 0 => m.beginOn w
  | t+1 => m.advance (run w b t) (b t)

theorem position (w : Word) (b : Nat → Bool) (t : Nat) :
    (m.run w b t).pos ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    have shift (z : Direction) (i : Nat) : move z i ≤ i+1 := by
      cases z <;> simp [move] <;> omega
    exact Nat.le_trans (shift _ _) (Nat.succ_le_succ ih)

/-- A clock is an ordinary polynomial in the input length. -/
def language (p : Poly) (w : Word) : Prop :=
  ∃ b : Nat → Bool, m.final (m.run w b (p.atN w.size)).state = true

end Machine

/-- Pairing of nonnegative indices, evaluable by bounded arithmetic. -/
def packPair (x y : Nat) := (x+y)*(x+y)+x

theorem pair_unique {x y u v : Nat} :
    packPair x y = packPair u v ↔ x = u ∧ y = v := by
  have border (a b c d : Nat) (h : a+b < c+d) :
      packPair a b < packPair c d := by
    have p : (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) := Nat.mul_le_mul h h
    rw [Nat.succ_mul,Nat.mul_succ] at p
    unfold packPair
    omega
  constructor
  · intro e
    have z : x+y = u+v := by
      have l : ¬ x+y < u+v := fun h => Nat.ne_of_lt (border x y u v h) e
      have r : ¬ u+v < x+y := fun h => Nat.ne_of_lt (border u v x y h) e.symm
      omega
    unfold packPair at e
    rw [z] at e
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

inductive Key
  | bit (t : Nat)
  | head (t i q : Nat)
  | cell (t i a : Nat)
  | active (t i q a : Nat)

def Key.id : Key → Nat
  | .bit t => 4*t
  | .head t i q => 4*packPair (packPair t i) q + 1
  | .cell t i a => 4*packPair (packPair t i) a + 2
  | .active t i q a => 4*packPair (packPair t i) (packPair q a) + 3

theorem key_unique {x y : Key} (h : x.id = y.id) : x = y := by
  cases x <;> cases y <;> simp only [Key.id] at h <;> try omega
  all_goals
    simp only [Nat.add_right_cancel_iff,Nat.mul_left_cancel_iff (by decide : 0 < 4),pair_unique] at h
    simp only [Key.bit.injEq,Key.head.injEq,Key.active.injEq,Key.cell.injEq]
    omega

def On (v : Valuation) (k : Key) := v k.id = true

/-- Each implication in a transition has two premises and one
conclusion. The bit for time t is shared by all active transitions. -/
def Transitions (m : Machine) (v : Valuation) (w t i : Nat)
    (q : Fin m.states) (a : Fin m.alphabet) : Prop :=
  (On v (.head t i q.val) → On v (.cell t i a.val) → On v (.active t i q.val a.val)) ∧
  (∀ b : Bool,
    let z := m.step q a b
    (On v (.active t i q.val a.val) → v (Key.bit t).id = b →
      On v (.head (t+1) (move z.way i) z.target.val)) ∧
    (On v (.active t i q.val a.val) → v (Key.bit t).id = b →
      On v (.cell (t+1) i z.write.val))) ∧
  (∀ j, j < w → j ≠ i →
    On v (.head t i q.val) → On v (.cell t j a.val) → On v (.cell (t+1) j a.val))

def span (w : Word) (T : Nat) := w.size + T + 1

/-- No uniqueness clauses are needed. Along the indicated choices the
actual head, state and symbols are all forced to be present. -/
def Constraints (m : Machine) (w : Word) (T : Nat) (v : Valuation) :=
  On v (.head 0 0 m.start.val) ∧
  (∀ i, i < span w T → On v (.cell 0 i (m.initial w[i]?).val)) ∧
  (∀ t, t < T → ∀ i, i < span w T → ∀ q a,
    Transitions m v (span w T) t i q a) ∧
  (∀ i, i < span w T → ∀ q : Fin m.states, m.final q = false →
    v (Key.head T i q.val).id = false)

def choices (v : Valuation) (t : Nat) := v (Key.bit t).id

variable {m : Machine} {w : Word} {T : Nat} {v : Valuation}

theorem forced (h : Constraints m w T v) (t : Nat) (ht : t ≤ T) :
    let r := m.run w (choices v) t
    On v (.head t r.pos r.state.val) ∧
    ∀ j, j < span w T → On v (.cell t j (r.tape j).val) := by
  induction t with
  | zero => exact ⟨h.1,h.2.1⟩
  | succ t ih =>
    let r := m.run w (choices v) t
    obtain ⟨head,words⟩ := ih (by omega)
    have inside : r.pos < span w T := by
      have : r.pos ≤ t := m.position _ _ _
      unfold span
      omega
    have step := h.2.2.1 t ht r.pos inside r.state
    have on := (step (r.tape r.pos)).1 head (words _ inside)
    have go := (step (r.tape r.pos)).2.1 (choices v t)
    refine ⟨go.1 on rfl,?_⟩
    intro j hj
    rw [Machine.run]
    change On v (.cell (t+1) j ((if j = r.pos then _ else r.tape j) : Fin m.alphabet).val)
    by_cases e : j = r.pos
    · rw [if_pos e,e]
      exact go.2 on rfl
    · rw [if_neg e]
      exact (step (r.tape j)).2.2 j hj e head (words j hj)

theorem sound (h : Constraints m w T v) :
    m.final (m.run w (choices v) T).state = true := by
  have i := m.position w (choices v) T
  rw [← Bool.eq_false_imp_eq_true]
  intro bad
  have f := h.2.2.2 (m.run w (choices v) T).pos (by unfold span; omega) _ bad
  have g := (forced h T (Nat.le_refl _)).1
  unfold On at g
  simp [g] at f

end ThreeRows.Bounded.Tableau
