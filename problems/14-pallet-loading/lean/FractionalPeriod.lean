import Lean.Elab.Tactic.Omega

namespace PalletLoading.FractionalPeriod

/-- A placement with weight measured in quarters. -/
structure Placement where
  x : Nat
  y : Nat
  width : Nat
  height : Nat
  quarters : Nat

private def orbit (w h : Nat) (xs ys : List Nat) (q : Nat) : List Placement :=
  xs.flatMap fun x => ys.flatMap fun y =>
    let x' := 32 - w - x
    let y' := 22 - h - y
    (if x = x' then [x] else [x, x']).flatMap fun a =>
      (if y = y' then [y] else [y, y']).map fun b => ⟨b, a, h, w, q⟩

/-- The explicit rational placements for the `22 × 32` seed. -/
def seed : List Placement :=
  orbit 4 5 [10, 12, 14] [4, 8] 1 ++
  orbit 5 4 [10, 12] [4] 1 ++
  orbit 4 5 [0, 4, 8] [0, 5] 2 ++
  orbit 5 4 [0, 5, 10, 12] [0] 2 ++
  orbit 5 4 [0, 5] [4, 8] 2

/-- Quarters of a full cell assigned by all placements covering that cell. -/
def coverage (tiles : List Placement) (x y : Nat) : Nat :=
  (tiles.foldl (fun total t =>
    if t.y.ble y && y.blt (t.y + t.height) && t.x.ble x && x.blt (t.x + t.width) then
      total + t.quarters else total) 0)

def valid (h : Nat) (p : Placement) : Prop :=
  p.x + p.width ≤ 22 ∧ p.y + p.height ≤ h ∧
  ((p.width = 4 ∧ p.height = 5) ∨ (p.width = 5 ∧ p.height = 4)) ∧
  0 < p.quarters

private instance (h : Nat) (p : Placement) : Decidable (valid h p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem valid_of_all (tiles : List Placement) (h : Nat)
    (checked : tiles.all (fun p => decide (valid h p)) = true) :
    ∀ p ∈ tiles, valid h p := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem seed_valid : ∀ p ∈ seed, valid 32 p :=
  valid_of_all seed 32 (by decide)

theorem seed_mass : (seed.map Placement.quarters).sum = 4 * 35 := by decide

private theorem capacity_of_rows (tiles : List Placement) (h : Nat)
    (checked : (List.range h).all (fun y =>
      (List.range 22).all (fun x => (coverage tiles x y).ble 4)) = true) :
    ∀ x < 22, ∀ y < h, coverage tiles x y ≤ 4 := by
  have hrows : ∀ y ∈ List.range h, ∀ x ∈ List.range 22, coverage tiles x y ≤ 4 := by
    simpa only [List.all_eq_true, Nat.ble_eq] using checked
  intro x hx y hy
  exact hrows y (List.mem_range.mpr hy) x (List.mem_range.mpr hx)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seed_capacity : ∀ x < 22, ∀ y < 32, coverage seed x y ≤ 4 :=
  capacity_of_rows seed 32 (by decide +kernel)

/-- Reachable states after processing the indicated number of rows. -/
def run {S : Type u} (step : Nat → S → S) (initial : S) : Nat → S
  | 0 => initial
  | n + 1 => step n (run step initial n)

/-- Equal frontier states one transition period apart remain equal at every later row. -/
theorem repeat_offset {S : Type u} (step : Nat → S → S) (initial : S) (base period : Nat)
    (step_periodic : ∀ y, step (y + period) = step y)
    (checkpoints : run step initial (base + period) = run step initial base) (d : Nat) :
    run step initial (base + d + period) = run step initial (base + d) := by
  induction d with
  | zero => simpa using checkpoints
  | succ d ih =>
      rw [show base + (d + 1) + period = (base + d + period) + 1 by omega]
      rw [show base + (d + 1) = (base + d) + 1 by omega]
      simp only [run]
      rw [step_periodic, ih]

/-- The single checkpoint equality suffices for every extension by the period. -/
theorem repeat_at_multiples {S : Type u} (step : Nat → S → S) (initial : S) (base period : Nat)
    (step_periodic : ∀ y, step (y + period) = step y)
    (checkpoints : run step initial (base + period) = run step initial base) (k : Nat) :
    run step initial (base + period * k) = run step initial base := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      rw [repeat_offset step initial base period step_periodic checkpoints (period * k), ih]

/-- A row step depending only on phase modulo five repeats every twenty rows. -/
theorem repeat_width22_frontiers {S : Type u} (phaseStep : Nat → S → S) (initial : S)
    (checkpoints : run (fun y => phaseStep (y % 5)) initial 52 =
      run (fun y => phaseStep (y % 5)) initial 32) (k : Nat) :
    run (fun y => phaseStep (y % 5)) initial (32 + 20 * k) =
      run (fun y => phaseStep (y % 5)) initial 32 := by
  exact repeat_at_multiples (fun y => phaseStep (y % 5)) initial 32 20
    (fun y => congrArg phaseStep (show (y + 20) % 5 = y % 5 by omega)) checkpoints k

/-- Classify the possible row profiles when the row has at most two vacancies. -/
theorem row_profiles (p q vacancies : Nat) (h : 4 * p + 5 * q + vacancies = 22)
    (hv : vacancies ≤ 2) :
    (vacancies = 0 ∧ p = 3 ∧ q = 2) ∨
    (vacancies = 1 ∧ p = 4 ∧ q = 1) ∨
    (vacancies = 2 ∧ p = 5 ∧ q = 0) ∨
    (vacancies = 2 ∧ p = 0 ∧ q = 4) := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hq with hq | hq | hq | hq | hq <;> omega

/-- Express both tile counts as their full-row baselines with vacancy corrections. -/
theorem row_balance (p q vacancies : Nat) (h : 4 * p + 5 * q + vacancies = 22)
    (hv : vacancies ≤ 2) :
    let exceptional := if p = 0 ∧ q = 4 then 1 else 0
    p + 5 * exceptional = 3 + vacancies ∧
      q + vacancies = 2 + 4 * exceptional ∧
      2 * exceptional ≤ vacancies := by
  rcases row_profiles p q vacancies h hv with h₀ | h₁ | h₂ | h₃
  · rcases h₀ with ⟨rfl, rfl, rfl⟩
    decide
  · rcases h₁ with ⟨rfl, rfl, rfl⟩
    decide
  · rcases h₂ with ⟨rfl, rfl, rfl⟩
    decide
  · rcases h₃ with ⟨rfl, rfl, rfl⟩
    decide

/-- A high residue class modulo five has one extra row and two vacancies.
Balancing the tall-tile count forces exactly one exceptional profile. -/
theorem one_exception_per_high_class (rows exceptions : Nat)
    (balance : 3 * (rows + 1) + 2 = 3 * rows + 5 * exceptions) :
    exceptions = 1 := by
  omega

/-- Two exceptional profiles cannot give equal short-tile counts in four residue classes.
`rows` is the common number of rows in each class modulo four. -/
theorem impossible_short_tile_balance (rows a b c d : Nat)
    (total : a + b + c + d = 2)
    (hab : 2 * rows + 2 * a = 2 * rows + 2 * b)
    (hac : 2 * rows + 2 * a = 2 * rows + 2 * c)
    (had : 2 * rows + 2 * a = 2 * rows + 2 * d) : False := by
  omega

end PalletLoading.FractionalPeriod

#print axioms PalletLoading.FractionalPeriod.seed_capacity
