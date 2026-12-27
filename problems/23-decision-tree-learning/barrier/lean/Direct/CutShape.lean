import Direct.BudgetFixing
import Direct.BudgetWeight

/-! Small ranks, paired leaves and a single fixed coordinate. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type}

/-- Count the tests with two leaf children. The definition uses no labels. -/
def buds : Budget.Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => max 1 (buds l + buds r)

theorem buds_zero (t : Budget.Tree I) : buds t = 0 ↔ ∃ b, t = .leaf b := by
  cases t <;> simp [buds]

theorem price (t : Budget.Tree I) (live : 0 < t.rank) :
    2 ^ t.rank ≤ 2 * buds t := by
  induction t with
  | leaf => simp [Budget.Tree.rank] at live
  | ask i l r left right =>
    rw [Budget.Tree.rank, combine, buds]
    split
    · rename_i h
      rw [h,pow_succ]
      by_cases n : 0 < r.rank
      · have a := left (h.symm ▸ n)
        have b := right n
        rw [h] at a
        omega
      · rw [Nat.eq_zero_of_not_pos n, pow_zero]
        omega
    · rename_i h
      rcases le_total l.rank r.rank with m | m
      · rw [max_eq_right m]
        have := right (by omega)
        omega
      · rw [max_eq_left m]
        have := left (by omega)
        omega

variable [DecidableEq I]

theorem pin_rank (t : Budget.Tree I) (i : I) (b : Bool) :
    (t.fix i b).rank ≤ t.rank := by
  induction t with
  | leaf => exact le_rfl
  | ask j l r hl hr =>
    rw [Budget.Tree.fix, Budget.Tree.rank]
    have h := sides l.rank r.rank
    split
    · cases b <;> simp <;> omega
    rw [Budget.Tree.rank]
    exact combine_mono hl hr

theorem pin_only (t : Budget.Tree I) (S : Finset I) (i : I) (b : Bool)
    (a : t.only (· ∈ S)) : (t.fix i b).only (· ∈ S.erase i) := by
  induction t with
  | leaf => trivial
  | ask j l r left right =>
    rw [Budget.Tree.only] at a
    have hl := left a.2.1
    have hr := right a.2.2
    rw [Budget.Tree.fix]
    split
    · cases b
      · exact hl
      · exact hr
    · rename_i h
      exact ⟨mem_erase.mpr ⟨h,a.1⟩,hl,hr⟩

abbrev Word (I : Type) := I → Bool

def face (C : Set (Word I)) (i : I) (b : Bool) := {x ∈ C | x i = b}

omit [DecidableEq I] in
theorem smaller (C : Set (Word I)) (i : I) (b : Bool) : face C i b ⊆ C :=
  fun _ h => h.1

def models (t : Budget.Tree I) (S : Finset I) (C : Set (Word I))
    (f : Word I → Bool) (r : ℕ) : Prop :=
  t.only (· ∈ S) ∧ t.rank ≤ r ∧ ∀ x ∈ C, t.read x = f x

def fits (S : Finset I) (C : Set (Word I)) (f : Word I → Bool) (r : ℕ) :=
  ∃ t : Budget.Tree I, models t S C f r

variable {S : Finset I} {C : Set (Word I)} {f : Word I → Bool} {r : ℕ}

theorem restrict_fit (h : fits S C f r) (i : I) (b : Bool) :
    fits (S.erase i) (face C i b) f r := by
  obtain ⟨t,ok,cap,agree⟩ := h
  refine ⟨t.fix i b, pin_only _ _ _ _ ok, (pin_rank _ _ _).trans cap, ?_⟩
  rintro x ⟨hx,e⟩
  rw [Budget.Tree.fix_read, pin, ← e, Function.update_eq_self]
  exact agree x hx

/-- A nonconstant comparator offers at least one low-rank first arm. -/
theorem offer (h : fits S C f r)
    (live : ¬ ∃ b, ∀ x ∈ C, f x = b) :
    0 < r ∧ ∃ i ∈ S, ∃ b, fits (S.erase i) (face C i b) f (r-1) := by
  obtain ⟨t,ok,cap,agree⟩ := h
  cases t with
  | leaf b => exact (live ⟨b,fun x hx => (agree x hx).symm⟩).elim
  | ask i l u =>
    rw [Budget.Tree.rank] at cap
    rw [Budget.Tree.only] at ok
    have a := sides l.rank u.rank
    refine ⟨by omega, i, ok.1, ?_⟩
    rcases a.2.2 with m|m
    · refine ⟨false, ?_⟩
      have p : fits S (face C i false) f (r-1) := by
        refine ⟨l,ok.2.1,by omega, ?_⟩
        rintro x ⟨hx,e⟩
        simpa [Budget.Tree.read,e] using agree x hx
      obtain ⟨t,ot,ct,at'⟩ := restrict_fit p i false
      exact ⟨t,ot,ct,fun x hx => at' x ⟨hx,hx.2⟩⟩
    · refine ⟨true, ?_⟩
      have p : fits S (face C i true) f (r-1) := by
        refine ⟨u,ok.2.2,by omega, ?_⟩
        rintro x ⟨hx,e⟩
        simpa [Budget.Tree.read,e] using agree x hx
      obtain ⟨t,ot,ct,at'⟩ := restrict_fit p i true
      exact ⟨t,ot,ct,fun x hx => at' x ⟨hx,hx.2⟩⟩

end Direct.Cut
