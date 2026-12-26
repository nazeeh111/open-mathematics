import Direct.BudgetTree

/-! Optimum rank and restriction to either answer of a probe. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I : Type} [DecidableEq I]

def pin (f : (I → Bool) → Bool) (i : I) (b : Bool) :=
  fun x => f (Function.update x i b)

def Tree.fix (i : I) (v : Bool) : Tree I → Tree I
  | .leaf b => .leaf b
  | .ask j l r =>
    if j = i then (if v then r.fix i v else l.fix i v)
    else .ask j (l.fix i v) (r.fix i v)

theorem Tree.fix_read (t : Tree I) (i : I) (v : Bool) (x : I → Bool) :
    (t.fix i v).read x = pin t.read i v x := by
  unfold pin
  induction t with
  | leaf => rfl
  | ask j l r ih jh =>
    by_cases h : j = i
    · subst j
      cases v <;> simp [Tree.fix, Tree.read, ih, jh]
    · simp [Tree.fix, Tree.read, h, Function.update_of_ne, ih, jh]

def Represented (f : (I → Bool) → Bool) :=
  ∃ r, ∃ t : Tree I, t.read = f ∧ t.rank = r

def best (f : (I → Bool) → Bool) : ℕ :=
  if a : Represented f then Nat.find a else 0

variable {f : (I → Bool) → Bool} {i : I}

omit [DecidableEq I] in
theorem attains (a : Represented f) :
    ∃ t : Tree I, t.read = f ∧ t.rank = best f := by
  rw [best, dif_pos a]
  exact Nat.find_spec a

omit [DecidableEq I] in
theorem best_le (t : Tree I) (h : t.read = f) : best f ≤ t.rank := by
  have a : Represented f := ⟨_,t,h,rfl⟩
  rw [best, dif_pos a]
  exact Nat.find_min' a ⟨t,h,rfl⟩

theorem pin_rep (a : Represented f) (i : I) (b : Bool) :
    Represented (pin f i b) := by
  obtain ⟨t,h,_⟩ := attains a
  exact ⟨_,t.fix i b,by rw [← h]; exact funext (t.fix_read i b), rfl⟩

theorem pin_join (a : Represented f) (i : I) :
    best f ≤ combine (best (pin f i false)) (best (pin f i true)) := by
  obtain ⟨l,hl,al⟩ := attains (pin_rep a i false)
  obtain ⟨r,hr,ar⟩ := attains (pin_rep a i true)
  rw [← al, ← ar]
  apply best_le (Tree.ask i l r)
  funext x
  rw [Tree.read, hl, hr, pin, pin]
  split
  · rename_i e
    rw [← e, Function.update_eq_self]
  · rename_i e
    have h : x i = false := by cases a : x i <;> simp_all
    rw [← h, Function.update_eq_self]

omit [DecidableEq I] in
theorem best_zero (a : Represented f) (h : best f = 0) :
    ∃ b, ∀ x, f x = b := by
  obtain ⟨t,u,v⟩ := attains a
  rw [← u]
  cases t with
  | leaf b => exact ⟨b,fun _ => rfl⟩
  | ask i l r =>
    rw [Tree.rank] at v
    have := sides l.rank r.rank
    omega

omit [DecidableEq I] in
theorem zero_best (b : Bool) (h : ∀ x, f x = b) : best f = 0 :=
  Nat.eq_zero_of_le_zero (best_le (.leaf b) (funext fun x => (h x).symm))

end Direct.Budget
