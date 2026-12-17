import Direct.StableGuide

/-! Build an ordinary tree by finite search, using no representation of the target as advice. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

abbrev Result (I : Type) := Option (UniformBarrier.Tree I)

variable {I : Type} [DecidableEq I] [Fintype I]
  {f : Fn I} {i : I} {d : ℕ} {K : Finset I} {next : I → Bool → Result I}

/-- A split only uses two successfully returned trees. -/
def ready (K : Finset I) (next : I → Bool → Result I) (i : I) :=
  i ∈ K ∧ (next i false).isSome = true ∧ (next i true).isSome = true

def select (K : Finset I) (next : I → Bool → Result I) : Result I :=
  if h : ∃ i, ready K next i then
    some (.ask h.choose ((next h.choose false).get h.choose_spec.2.1)
      ((next h.choose true).get h.choose_spec.2.2))
  else none

def safe (f : Fn I) (d : ℕ) (q : Result I) : Prop :=
  ∀ T, q = some T → height T ≤ d ∧ T.run = f

def success (q : Result I) : Prop := q.isSome = true

theorem select_sound (child : ∀ i ∈ K, ∀ v, safe (step f i v) d (next i v)) :
    safe f (d+1) (select K next) := by
  intro t ht
  unfold select at ht
  split at ht
  next ex =>
    have working (v : Bool) (ok : (next ex.choose v).isSome = true) :=
      child ex.choose ex.choose_spec.1 v _ (Option.some_get ok).symm
    obtain ⟨cl,el⟩ := working false ex.choose_spec.2.1
    obtain ⟨cr,er⟩ := working true ex.choose_spec.2.2
    cases Option.some.inj ht
    constructor
    · rw [height]; omega
    funext x
    rw [UniformBarrier.Tree.run,el,er]
    cases val : x ex.choose <;> simpa using step_same (f := f) val
  next => contradiction

omit [DecidableEq I] in
theorem select_success (mem : i ∈ K) (each : ∀ v, success (next i v)) :
    success (select K next) := by
  have h : ∃ j, ready K next j := ⟨i,mem,each false,each true⟩
  unfold select
  rw [dif_pos h]
  rfl

def leafTry (f : Fn I) : Result I :=
  let c := f (fun _ => false)
  if (∀ x, f x = c) then some (.leaf c) else none

theorem leaf_safe (f : Fn I) (d : ℕ) : safe f d (leafTry f) := by
  intro t h
  unfold leafTry at h
  dsimp only at h
  split at h
  next ok =>
    cases Option.some.inj h
    exact ⟨Nat.zero_le _,funext fun x => (ok x).symm⟩
  next => contradiction

def free : ℕ → Fn I → Result I
  | 0, f => leafTry f
  | d+1, f =>
    if (leafTry f).isSome then leafTry f
    else select univ fun i v => free d (step f i v)

theorem free_safe (f : Fn I) (d : ℕ) : safe f d (free d f) := by
  induction d generalizing f with
  | zero => exact leaf_safe _ _
  | succ d ih =>
    rw [free]
    split
    · exact leaf_safe _ _
    exact select_sound fun i _ v => ih _

theorem free_success (real : Realized d f) : success (free d f) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨T,h,rfl⟩ := real
    cases T with
    | leaf v => simp [free,leafTry,UniformBarrier.Tree.run,success]
    | ask => rw [height] at h; omega
  | succ d ih =>
    obtain ⟨T,h,rfl⟩ := real
    cases T with
    | leaf v => simp [free,leafTry,UniformBarrier.Tree.run,success]
    | ask i l r =>
      rw [free]
      split
      next eq => exact eq
      next => exact select_success (mem_univ i) fun v => ih (descend h v)

end Direct.Stability
