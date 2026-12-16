import Direct.OracleGrow

/-! Bounds for monochromatic subcubes that are maximal by inclusion.
Both labels are counted at once. Values outside a pattern are ignored. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

variable {I : Type} [DecidableEq I] {f : Fn I}
  {a w : ℕ} {P T : Finset I} {x : Input I} {i : I} {b : Bool}

def Mono (f : Fn I) (S : Finset I) (x : Input I) :=
  ∀ y : Input I, Agrees S y x → f y = f x

def Prime (f : Fn I) (S : Finset I) (x : Input I) :=
  Mono f S x ∧ ∀ R ⊆ S, Mono f R x → S ⊆ R

def Flat (f : Fn I) := ∀ u v, f u = f v

def step (f : Fn I) (i : I) (b : Bool) := pin {i} (fun _ => b) f

theorem step_low (low : Low a f) : Low a (step f i b) := pin_low low _ _

theorem step_same (h : x i = b) : step f i b x = f x := by
  unfold step pin
  congr 1
  funext j
  by_cases e : j = i
  · subst j
    simp [fixBits,h]
  simp [fixBits,e]

theorem Mono.down (h : Mono f P x) (atBit : x i = b) :
    Mono (step f i b) (P.erase i) x := by
  intro y e
  rw [step_same atBit]
  apply h
  intro j hj
  by_cases eq : j = i
  · subst j
    simp [fixBits,atBit]
  simpa [fixBits,eq] using e j (mem_erase.mpr ⟨eq,hj⟩)

theorem Mono.up (h : Mono (step f i b) T x) (atBit : x i = b) :
    Mono f (insert i T) x := by
  intro y e
  have eq := (e i (mem_insert_self _ _)).trans atBit
  rw [← step_same (f := f) eq,← step_same (f := f) atBit]
  exact h y (fun j hj => e j (mem_insert_of_mem hj))

theorem Prime.down (h : Prime f P x) (mem : i ∈ P) (atBit : x i = b) :
    Prime (step f i b) (P.erase i) x := by
  refine ⟨h.1.down atBit,?_⟩
  intro S sub mono
  have rest := h.2 (insert i S) (insert_subset mem (sub.trans (erase_subset _ _))) (mono.up atBit)
  intro j hj
  exact (mem_insert.mp (rest (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1

omit [DecidableEq I] in
theorem Prime.empty (h : Prime f P x) (flat : Flat f) : P = ∅ :=
  Subset.antisymm (h.2 ∅ (empty_subset _) (fun _ _ => flat _ _)) (empty_subset _)

variable [Fintype I]

/-- A single moving block works at all points, by reducing binary degree. -/
theorem crossing (low : Low a f) (differs : ¬Flat f) :
    ∃ S : Finset I, S.card ≤ a ∧ ∀ x, Moves f S x := by
  induction a generalizing f with
  | zero => exact False.elim (differs low)
  | succ a ih =>
    have ex : ∃ i x, diff f i x = true := by
      by_contra! none
      apply differs
      exact edges (fun i x => by simpa using none i x)
    obtain ⟨i,x,hit⟩ := ex
    by_cases flat : Flat (diff f i)
    · refine ⟨insert i ∅,by simp,fun y => diff_witness (.inr ?_)⟩
      exact (flat y x).trans hit
    obtain ⟨S,size,all⟩ := ih (low i) flat
    exact ⟨insert i S,(card_insert_le _ _).trans (Nat.succ_le_succ size),
      fun y => diff_witness (.inl (all y))⟩

omit [Fintype I] [DecidableEq I] in
theorem Mono.hit (h : Mono f P x) (all : ∀ y, Moves f T y) : ∃ i ∈ T, i ∈ P := by
  obtain ⟨y,outside,ne⟩ := all x
  by_contra! disj
  apply ne
  exact h y (fun _ inP => outside _ (fun h => disj _ h inP))

end Direct.Primes
