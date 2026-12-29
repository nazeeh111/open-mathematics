import Direct.CutShape

/-! Rank search with an approximate constant test at each restriction. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I]

abbrev Rules (I : Type) := Set (Word I) → Option Bool
abbrev OptionTree (I : Type) := Option (Budget.Tree I)

def chooseArm (tr : I → Bool → OptionTree I) :
    List (I × Bool) → Option (I × Bool × Budget.Tree I)
  | [] => none
  | (i,b)::xs =>
    match tr i b with
    | none => chooseArm tr xs
    | some t => some (i,b,t)

variable {tr : I → Bool → OptionTree I} {xs : List (I × Bool)}
  {i : I} {b : Bool} {t : Budget.Tree I}

omit [DecidableEq I] in
theorem no_arm (h : chooseArm tr xs = none) (m : (i,b) ∈ xs) :
    tr i b = none := by
  induction xs with
  | nil => simp at m
  | cons x xs ih =>
    rcases x with ⟨j,c⟩
    rw [chooseArm] at h
    cases e : tr j c with
    | none =>
      simp only [e] at h
      rcases List.mem_cons.mp m with m | m
      · cases m
        exact e
      · exact ih h m
    | some u => simp [e] at h

omit [DecidableEq I] in
theorem picked_arm (h : chooseArm tr xs = some (i,b,t)) :
    (i,b) ∈ xs ∧ tr i b = some t := by
  induction xs with
  | nil => simp [chooseArm] at h
  | cons x xs ih =>
    rcases x with ⟨j,c⟩
    rw [chooseArm] at h
    cases e : tr j c with
    | none =>
      simp only [e] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    | some u =>
      simp only [e, Option.some.injEq] at h
      cases h
      exact ⟨List.mem_cons_self,e⟩

def moves (S : Finset I) := (S ×ˢ (univ : Finset Bool)).toList

omit [DecidableEq I] in
@[simp]
theorem mem_moves {S : Finset I} : (i,b) ∈ moves S ↔ i ∈ S := by
  simp [moves]

def attach (i : I) (b : Bool) (light heavy : Budget.Tree I) : Budget.Tree I :=
  if b then .ask i heavy light else .ask i light heavy

def step (first : I → Bool → OptionTree I)
    (other : I → Bool → OptionTree I) (S : Finset I) : OptionTree I :=
  match chooseArm first (moves S) with
  | none => none
  | some (i,b,t) => (other i (!b)).map (attach i b t)

omit [DecidableEq I] in
theorem step_ok {a z : I → Bool → OptionTree I} {S : Finset I}
    (lo : ∃ i ∈ S, ∃ b u, a i b = some u)
    (hi : ∀ i ∈ S, ∀ b, ∃ u, z i b = some u) :
    ∃ u, step a z S = some u := by
  unfold step
  cases v : chooseArm a (moves S) with
  | none =>
    obtain ⟨i,m,b,u,e⟩ := lo
    have clash := (no_arm v ((mem_moves (b := b)).mpr m)).symm.trans e
    contradiction
  | some res =>
    rcases res with ⟨j,c,u⟩
    obtain ⟨w,hw⟩ := hi j (mem_moves.mp (picked_arm v).1) (!c)
    exact ⟨attach j c u w, by simp [hw]⟩

omit [DecidableEq I] in
theorem step_parts {a z : I → Bool → OptionTree I} {S : Finset I}
    (h : step a z S = some t) :
    ∃ i ∈ S, ∃ b u w, a i b = some u ∧ z i (!b) = some w ∧ t = attach i b u w := by
  unfold step at h
  cases v : chooseArm a (moves S) with
  | none => simp [v] at h
  | some res =>
    rcases res with ⟨j,c,u⟩
    have p := picked_arm v
    cases e : z j (!c) with
    | none => simp [v,e] at h
    | some w =>
      refine ⟨j,mem_moves.mp p.1,c,u,w,p.2,e,?_⟩
      simpa [v,e] using h.symm

/-- The first successful arm is binding. There is only one full-budget call. -/
def search (A : Rules I) :
    ℕ → Finset I → Set (Word I) → ℕ → OptionTree I
  | 0, _, C, _ => some (.leaf ((A C).getD false))
  | d+1, S, C, r =>
    match A C with
    | some a => some (.leaf a)
    | none =>
      if r = 0 then none else
        step (fun i b => search A d (S.erase i) (face C i b) (r-1))
          (fun i b => search A d (S.erase i) (face C i b) r) S

/-- The condition is local to reachable faces. Only the hidden comparator
needs to be recognised at every constant restriction. -/
def ready (A : Rules I) (f : Word I → Bool) :
    ℕ → Finset I → Set (Word I) → Prop
  | 0, _, _ => True
  | d+1, S, C =>
     (A C = none → ¬ ∃ b, ∀ x ∈ C, f x = b) ∧
     ∀ i ∈ S, ∀ b, ready A f d (S.erase i) (face C i b)

variable {S : Finset I} {C : Set (Word I)} {f : Word I → Bool}
  {r d : ℕ} {A : Rules I}

/-- Failure rules out every comparator recognised by the stop rule. -/
theorem found (ok : ready A f d S C) (h : fits S C f r) :
    ∃ u, search A d S C r = some u := by
  induction d generalizing r S C with
  | zero => exact ⟨_, rfl⟩
  | succ d ih =>
    rw [ready] at ok
    rw [search]
    cases e : A C with
    | some a => exact ⟨_, rfl⟩
    | none =>
      obtain ⟨pos,i,mi,b,low⟩ := offer h (ok.1 e)
      simp only [if_neg (Nat.ne_of_gt pos)]
      exact step_ok ⟨i,mi,b,ih (ok.2 i mi b) low⟩
        (fun j m c => ih (ok.2 j m c) (restrict_fit h j c))

end Direct.Cut
