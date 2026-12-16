import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Rational rotation and a single delay. All correlations are ordinary
finite sums. A zero extension avoids end conventions during the descent. -/
namespace RationalGolay
open Finset
set_option maxHeartbeats 850000
set_option Elab.async false
abbrev Row := ℕ → ℚ
abbrev Col := ℕ → ℚ × ℚ

def dot (x y : ℚ × ℚ) : ℚ := x.1*y.1+x.2*y.2

def ac (v : Col) (n k : ℕ) := ∑ i ∈ range n, dot (v i) (v (i+k))

def start (v : Col) := v 0 = (1,0)
def finite (n : ℕ) (v : Col) := ∀ i, n ≤ i → v i = (0,0)
def good (n : ℕ) (v : Col) := ∀ k : ℕ, 0<k → ac v n k=0

def gate (t : ℚ) (v : Col) : Col := fun i =>
  ((v i).1 - t*(v i).2,
   match i with
   | 0 => 0
   | j+1 => t*(v j).1+(v j).2)

def one : Col := fun i => if i=0 then (1,0) else (0,0)
def run : List ℚ → Col
  | [] => one
  | t::ts => gate t (run ts)

def cost : List ℚ → ℚ
  | [] => 1
  | t::ts => (1+t^2)*cost ts

def undo (t : ℚ) (a b : ℚ) : ℚ × ℚ :=
   ((a+t*b)/(1+t^2),(b-t*a)/(1+t^2))

def peel (v : Col) : Col := fun i => undo (v 1).2 (v i).1 (v (i+1)).2

theorem pos (t : ℚ) : 0<1+t^2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)

lemma recover_first (t a b : ℚ) : (undo t a b).1-t*(undo t a b).2 = a := by
  have h:1+t^2≠0:=(pos t).ne'
  simp only [undo]
  field_simp
  ring

lemma recover_second (t a b : ℚ) : t*(undo t a b).1+(undo t a b).2=b := by
  have h:1+t^2≠0:=(pos t).ne'
  simp only [undo]
  field_simp
  ring

lemma undo_dot (t a b c d : ℚ) :
    (1+t^2)*dot (undo t a b) (undo t c d) = a*c+b*d := by
  have h:1+t^2≠0:=(pos t).ne'
  simp only [dot,undo]
  field_simp
  ring

variable {v : Col} {n : ℕ}

lemma start_peel (s : start v) : start (peel v) := by
  have h:1+(v 1).2^2≠0:=(pos _).ne'
  unfold start at *
  simp only [peel,undo,s,zero_add]
  apply Prod.ext
  · simp only [mul_one,←pow_two,div_self h]
  · simp

theorem gate_peel (s : start v) : gate (v 1).2 (peel v)=v := by
  funext i
  apply Prod.ext
  · exact recover_first _ _ _
  · cases i with
    | zero => exact (congrArg Prod.snd s).symm
    | succ i => exact recover_second _ _ _

lemma start_run (L : List ℚ) : start (run L) := by
  induction L with
  | nil => simp [start,run,one]
  | cons t L ih =>
    unfold start at *
    simp [run,gate,ih]

lemma peel_run (t : ℚ) (L : List ℚ) :
    (run (t::L) 1).2=t ∧ peel (run (t::L))=run L := by
  have h:=start_run L
  unfold start at h
  have q : (run (t::L) 1).2=t := by simp [run,gate,h]
  refine ⟨q,?_⟩
  funext i
  unfold peel
  rw [q]
  have nz:1+t^2≠0:=(pos _).ne'
  apply Prod.ext <;> simp only [undo,run,gate] <;> field_simp <;> ring

theorem run_unique {L K : List ℚ} (len : L.length=K.length) (eq : run L=run K) :
    L=K := by
  induction L generalizing K with
  | nil => cases K <;> simp_all
  | cons a L ih =>
    cases K with
    | nil => simp at len
    | cons b K =>
      have s:=peel_run a L
      have t:=peel_run b K
      have e : a=b := s.1.symm.trans (by rw [eq];exact t.1)
      have f : run L=run K := s.2.symm.trans (by rw [eq];exact t.2)
      rw [e,ih (by simpa using len : L.length=K.length) f]

#print axioms gate_peel
#print axioms run_unique
end RationalGolay
