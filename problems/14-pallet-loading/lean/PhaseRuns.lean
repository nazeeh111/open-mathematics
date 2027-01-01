import PhaseNormal

/-! Run counts of the original phase word, without reducing any subword. -/
namespace PalletLoading.Phase
open List
variable {α : Type*} [DecidableEq α] {b k n t : ℕ}

/-- One run for the first symbol and one for every change of symbol. -/
def runs : List α → ℕ
  | [] => 0
  | [_] => 1
  | x::y::w => (if x = y then 0 else 1) + runs (y::w)

theorem runs_append (l r : List α) :
    runs (l ++ r) ≤ runs l + runs r ∧
    runs l + runs r ≤ runs (l ++ r) + 1 := by
  induction l with
  | nil => simp [runs]
  | cons x l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simp [runs]
      | cons y r =>
        simp only [cons_append,nil_append,runs]
        split <;> omega
    | cons y l =>
      simp only [cons_append,runs] at ih ⊢
      omega

theorem runs_replicate (x : α) (m : ℕ) :
    runs (replicate m x) = if m = 0 then 0 else 1 := by
  induction m with
  | zero => simp [runs]
  | succ n ih =>
    cases n with
    | zero => simp [runs]
    | succ n =>
      rw [replicate_succ,replicate_succ,runs]
      rw [← replicate_succ,ih]
      simp

theorem runs_put (l r : List α) (x : α) (m : ℕ) :
    runs (l ++ replicate m x ++ r) ≤ runs (l ++ r) + 2 := by
  have h := (runs_append (l ++ replicate m x) r).1
  have hl := (runs_append l (replicate m x)).1
  have hr := (runs_append l r).2
  have hx := runs_replicate x m
  split at hx <;> omega

/-- Each nonempty insertion consumes either a price unit or b letters. -/
theorem insertion_cost {m : ℕ} (hb : 0 < b) (hm : 0 < m) (l : ℕ) :
    1 + l / b ≤ price b 0 m + (l+m)/b := by
  unfold price
  split
  next eq =>
    have dvd := Nat.dvd_of_mod_eq_zero (m:=b) (n:=m) (by rw [← eq]; simp)
    have le := Nat.le_of_dvd hm dvd
    rw [zero_add]
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.add_mul,one_mul]
    have e := Nat.div_mul_le_self l b
    omega
  next =>
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.le_add_right l m)) 1

/-- The first nonempty insertion contributes just one run, every later
one at most two. A nonempty word has the sharper odd bound. -/
theorem Built.bound {w : List α} (h : Built b w k) (hb : 0 < b) :
    w = [] ∨ runs w + 1 ≤ 2 * (k + w.length / b) := by
  induction h with
  | empty => exact .inl rfl
  | @insert l r m c K x pos old cost ih =>
    right
    have charge := insertion_cost hb pos (l ++ r).length
    have len : (l ++ replicate m x ++ r).length = (l ++ r).length + m := by
      simp only [length_append,length_replicate]
      omega
    rw [len]
    rcases ih with emp | prior
    · have mono : l ++ replicate m x ++ r = replicate m x := by
        simp at emp
        simp [emp.1,emp.2]
      rw [mono,runs_replicate,if_neg (Nat.ne_of_gt pos)]
      have one := le_trans (Nat.le_add_right 1 ((l ++ r).length / b)) charge
      omega
    have step := runs_put l r x m
    omega

theorem sharpened {w : List α} {x : α} (hb : 0 < b)
    (path : Edits b (replicate n x) w k) (hn : w ≠ []) :
    runs w + 1 ≤ 2 * (price b 0 n + k + w.length / b) :=
  ((normalized path).bound hb).resolve_left hn

/-- Exact version requested for an initial word of a single phase,
including the empty column. -/
theorem phase_runs {w : List α} {x : α} (hb : 0 < b)
    (path : Edits b (replicate n x) w k) :
    runs w ≤ 2 * (k + w.length / b + 1) - 1 := by
  by_cases emp : w = []
  · subst w
    simp [runs]
  have strong := sharpened hb path emp
  have h := price_le b 0 n
  omega

/-- A complete history can be read backwards from the other wall.
The cheaper side of a split costs at most half the total price. -/
theorem both_walls {w : List α} {x y : α} {m D : ℕ} (hb : 0 < b)
    (left : Edits b (replicate n x) w k) (right : Edits b w (replicate m y) t)
    (budget : k + t ≤ 2*D) :
    runs w ≤ 2 * (D + w.length / b) + 1 := by
  have forward := phase_runs hb left
  have back := phase_runs hb right.reverse
  omega

#print axioms insertion_cost
#print axioms Built.bound
#print axioms sharpened
#print axioms phase_runs
#print axioms both_walls
end PalletLoading.Phase
