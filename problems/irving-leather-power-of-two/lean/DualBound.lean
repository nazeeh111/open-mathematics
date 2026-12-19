import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Upper vectors and backward tests for nonnegative integer transfers

All dimensions, state spaces, layers, transitions and cutoffs are parameters.
The forward table maximizes each coordinate separately. The backward pass
retains every linear form that can tie or exceed the threshold on some
path. The main equivalence recovers the answer at the initial vector.
-/

namespace IrvingLeather.DualBound
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {V S : Type}

abbrev Row (V : Type) := V → ℕ

structure Arc (S V : Type) where
  left : S
  right : S
  matrix : V → V → ℕ

abbrev Layer (S V : Type) := Finset (Arc S V)
abbrev Values (S V : Type) := S → Row V
abbrev Scores (S V : Type) := S → Finset (Row V)

variable [Fintype V]

def dot (u v : Row V) := ∑ i, u i * v i

def push (a : Arc S V) (v : Row V) : Row V := fun i => ∑ j, a.matrix i j * v j
def pull (a : Arc S V) (w : Row V) : Row V := fun j => ∑ i, w i * a.matrix i j

theorem transpose (a : Arc S V) (w v : Row V) :
    dot w (push a v) = dot (pull a w) v := by
  simp only [dot,push,pull,mul_sum,sum_mul,Nat.mul_assoc]
  rw [sum_comm]

theorem dot_le {u v : Row V} (h : u ≤ v) (w : Row V) :
    dot w u ≤ dot w v :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (h _)

theorem push_le (a : Arc S V) {u v : Row V} (h : u ≤ v) :
    push a u ≤ push a v :=
  fun _ => sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (h _)

/-- Each entry is free to choose a different incoming arc. -/
def advance (L : Layer S V) (U : Values S V) : Values S V :=
  fun s i => (L.filter (fun a => a.right = s)).sup
    fun a => push a (U a.left) i

theorem advance_le {L : Layer S V} {a : Arc S V} (ha : a ∈ L)
    {U : Values S V} {v : Row V} (h : v ≤ U a.left) :
    push a v ≤ advance L U a.right := by
  intro i
  exact (push_le a h i).trans (le_sup
    (f := fun b : Arc S V => push b (U b.left) i)
    (mem_filter.mpr ⟨ha,rfl⟩))

/-- An actual path to a terminal linear functional, with value at
    least the cutoff. A state has a finite set of terminal scores. -/
def attainable (c : ℕ) (G : Scores S V) :
    List (Layer S V) → S → Row V → Prop
  | [], s, v => ∃ w ∈ G s, c ≤ dot w v
  | L :: Ls, s, v =>
    ∃ a ∈ L, a.left = s ∧ attainable c G Ls a.right (push a v)

/-- Backward pruning on the forward upper vectors. -/
def forms (c : ℕ) (G : Scores S V) :
    List (Layer S V) → Values S V → Scores S V
  | [], U => fun s => (G s).filter fun w => c ≤ dot w (U s)
  | L :: Ls, U =>
    let later := forms c G Ls (advance L U)
    fun s => ((L.filter (fun a => a.left = s)).biUnion fun a =>
      (later a.right).image (pull a)).filter fun w => c ≤ dot w (U s)

theorem survives (c : ℕ) (G : Scores S V) (Ls : List (Layer S V))
    {s : S} {v : Row V} {U : Values S V} (h : v ≤ U s) :
    attainable c G Ls s v ↔ ∃ w ∈ forms c G Ls U s, c ≤ dot w v := by
  induction Ls generalizing U s v with
  | nil =>
    rw [attainable,forms]
    constructor
    · rintro ⟨w,hw,score⟩
      exact ⟨w,mem_filter.mpr ⟨hw,score.trans (dot_le h w)⟩,score⟩
    · rintro ⟨w,hw,score⟩
      exact ⟨w,(mem_filter.mp hw).1,score⟩
  | cons L Ls ih =>
    rw [attainable,forms]
    constructor
    · rintro ⟨a,ha,rfl,ok⟩
      obtain ⟨w,hw,score⟩ := (ih (advance_le ha h)).mp ok
      rw [transpose] at score
      refine ⟨pull a w,mem_filter.mpr ⟨?_,score.trans (dot_le h _)⟩,score⟩
      exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,
        mem_image.mpr ⟨w,hw,rfl⟩⟩
    · rintro ⟨y,hy,score⟩
      obtain ⟨a,ha,hit⟩ := mem_biUnion.mp (mem_filter.mp hy).1
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hit
      obtain ⟨aL,rfl⟩ := mem_filter.mp ha
      rw [← transpose] at score
      exact ⟨a,aL,rfl,(ih (advance_le aL h)).mpr ⟨w,hw,score⟩⟩

theorem exact_start (c : ℕ) (G : Scores S V) (Ls : List (Layer S V))
    (U : Values S V) (s : S) :
    attainable c G Ls s (U s) ↔ (forms c G Ls U s).Nonempty := by
  rw [survives c G Ls (U := U) le_rfl]
  constructor
  · rintro ⟨w,h,_⟩
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    refine ⟨w,h,?_⟩
    cases Ls <;> rw [forms] at h <;> exact (mem_filter.mp h).2

/-- Necessary leading-coordinate test for a suffix of unit leading weight. -/
theorem first_loss (w u v : Row V) (i : V) (unit : w i = 1)
    (h : v ≤ u) {c : ℕ} (ok : c ≤ dot w v) :
    c + u i ≤ dot w u + v i := by
  have e : dot w v + dot w (fun j => u j-v j) = dot w u := by
    unfold dot
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← Nat.mul_add,Nat.add_sub_of_le (h j)]
  have lo : w i * (u i - v i) ≤ dot w (fun j => u j-v j) :=
    single_le_sum (f := fun j => w j * (u j-v j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [unit,one_mul] at lo
  omega

theorem equivariant (p : Equiv.Perm V) (v w : Row V) :
    dot (w ∘ p.symm) (v ∘ p.symm) = dot w v := by
  simpa [dot] using (Equiv.sum_comp p.symm fun i => w i * v i)

#print axioms transpose
#print axioms survives
#print axioms exact_start
#print axioms first_loss
#print axioms equivariant

end
end IrvingLeather.DualBound
