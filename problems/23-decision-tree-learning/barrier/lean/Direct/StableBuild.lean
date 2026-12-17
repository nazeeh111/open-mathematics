import Direct.StableSearch

/-! Reconstruct an ordinary tree of the required depth by testing only the specified sets. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I]
  {f : Fn I} {P : Finset I} {a b d : ℕ}

/-- Only look inside P for the first b levels. -/
def middle : Finset I → ℕ → ℕ → Fn I → Result I
  | _, _, 0, f => leafTry f
  | _, 0, d+1, f => free (d+1) f
  | P, b+1, d+1, f => select P fun i v => middle (P.erase i) b d (step f i v)

theorem middle_safe (P : Finset I) (b d : ℕ) (f : Fn I) :
    safe f d (middle P b d f) := by
  induction d generalizing P b f with
  | zero => rw [middle]; exact leaf_safe f 0
  | succ d ih =>
    cases b with
    | zero => exact free_safe _ _
    | succ b =>
      rw [middle]
      exact select_sound fun i _ v => ih _ _ _

theorem middle_success (good : fromSet P b d f) :
    success (middle P b d f) := by
  induction d generalizing P b f with
  | zero =>
    rw [middle]
    rw [fromSet] at good
    have h := free_success good
    rw [free] at h
    exact h
  | succ d ih =>
    cases b with
    | zero => exact free_success (d := d+1) good
    | succ b =>
      rw [fromSet] at good
      rw [middle]
      obtain ⟨i,mem,each⟩ := good
      exact select_success mem fun v => ih (each v)

/-- The candidate set is computed once at the cut, before running
the middle search. -/
def build (d b : ℕ) : ℕ → Fn I → Result I
  | 0, f =>
    let P := heavy f
    if P.card = d then middle P b d f else none
  | a+1, f => select univ fun i v => build d b a (step f i v)

theorem build_safe (d b a : ℕ) (f : Fn I) :
    safe f (d+a) (build d b a f) := by
  induction a generalizing f with
  | zero =>
    rw [build]
    split
    · exact middle_safe _ _ _ _
    exact fun _ h => by contradiction
  | succ a ih =>
    rw [Nat.add_succ,build]
    exact select_sound fun i _ v => ih _

theorem build_success (plan : guided d b a f) :
    success (build d b a f) := by
  induction a generalizing f with
  | zero =>
    rw [guided] at plan
    simp only [build,plan.1,if_true]
    exact middle_success plan.2
  | succ a ih =>
    rw [guided] at plan
    obtain ⟨i,each⟩ := plan
    rw [build]
    exact select_success (mem_univ i) fun v => ih (each v)

def returns (d b a : ℕ) (f : Fn I) :=
  ∃ T, build d b a f = some T ∧ height T ≤ d+a ∧ T.run = f ∧ T.leaves ≤ 2^(d+a)

theorem finish (plan : guided d b a f) : returns d b a f := by
  have out := build_success plan
  cases eq : build d b a f with
  | none => simp [success,eq] at out
  | some T =>
    obtain ⟨height,e⟩ := build_safe _ _ _ _ _ eq
    exact ⟨T,eq,height,e,(number T).trans (Nat.pow_le_pow_right (by decide) height)⟩

theorem minimum_learn (fit : d+a ≤ Fintype.card I) (real : Realized (d+a) f)
    (A : Finset I) (m t b : ℕ) (low : ∀ i ∈ A, m ≤ edges f i)
    (almost : d*Fintype.card (Input I) ≤ (A.card+1-2^a)*m + t)
    (small : 2^b*(2^a*t) < Fintype.card (Input I)) (pos : 1 ≤ b) (cap : b ≤ d) :
    returns d b a f :=
  finish (find_prefix fit real A m t b low almost small pos cap)

theorem total_learn (fit : d ≤ Fintype.card I) (real : Realized d f) (t b : ℕ)
    (almost : d*Fintype.card (Input I) ≤ mass f + t)
    (small : 2^b*t < Fintype.card (Input I)) (pos : 1 ≤ b) (cap : b ≤ d) :
    returns d b 0 f :=
  finish (compile (a := 0) ⟨real,almost⟩ fit small pos cap)

end Direct.Stability
