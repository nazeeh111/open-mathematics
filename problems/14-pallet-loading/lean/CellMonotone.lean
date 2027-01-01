import CellPairs

/-!
Terminal rank tests make the threshold gate increasing in its two
positive inputs. For each side separately an old positive comparison
forces the new one when both are variable. This suffices to express
threshold monotonicity using pairs of comparison variables.
-/
namespace PalletLoading.Cells
variable {ι : Type*} {z w : Assignment ι}

def Persists (p q : Lit ι) (z : Assignment ι) : Prop :=
  p.key ≠ none → q.key ≠ none → p.eval z = true → q.eval z = true

theorem binary_persists (p q : Lit ι) : Binary (Persists p q) :=
  binary_of_pair p q fun a b => p.key ≠ none → q.key ≠ none → a = true → b = true

/-- If a monotonicity test fails, one variable from each side
can be pinned to keep the old inputs high and the new inputs low. -/
def lock (p q : Lit ι) (z : Assignment ι) : Lit ι :=
  match p, q with
  | .fixed _, _ => q
  | .choice _ _, .fixed _ => p
  | .choice _ _, .choice _ _ => if p.eval z then p else q

theorem lock_bounds {p q : Lit ι} (hz : Persists p q z)
    (same : (lock p q z).eval w = (lock p q z).eval z) :
    (p.eval z = true → p.eval w = true) ∧ (q.eval w = true → q.eval z = true) := by
  cases p with
  | fixed => exact ⟨id, fun e => same.symm.trans e⟩
  | choice i a =>
    cases q with
    | fixed => exact ⟨fun e => same.trans e,id⟩
    | choice j b =>
      by_cases hp : (Lit.choice i a).eval z = true
      · simp only [lock,if_pos hp] at same
        exact ⟨fun e => same.trans e, fun _ => hz (by simp [Lit.key]) (by simp [Lit.key]) hp⟩
      · simp only [lock,if_neg hp] at same
        exact ⟨fun e => False.elim (hp e), fun e => same.symm.trans e⟩

/-- A gate outputs a start threshold from the two side comparisons. -/
structure Gate (ι : Type*) where
  left : Lit ι
  right : Lit ι
  test : Bool → Bool → Prop
  increasing : ∀ {l r l' r'}, (l = true → l' = true) → (r = true → r' = true) →
    test l r → test l' r'

def Gate.on (g : Gate ι) (z : Assignment ι) : Prop :=
  g.test (g.left.eval z) (g.right.eval z)

def Step (g h : Gate ι) (z : Assignment ι) : Prop :=
  Persists g.left h.left z ∧ Persists g.right h.right z ∧ (g.on z → h.on z)

theorem binary_step (g h : Gate ι) : Binary (Step g h) := by
  intro z hz
  have hl := binary_persists g.left h.left z (hz.weaken fun _ hw => hw.1)
  have hr := binary_persists g.right h.right z (hz.weaken fun _ hw => hw.2.1)
  refine ⟨hl, hr, ?_⟩
  intro hg
  obtain ⟨w,hw,e,f⟩ := hz.match_pair (lock g.left h.left z) (lock g.right h.right z)
  obtain ⟨p,q⟩ := lock_bounds hl e
  obtain ⟨r,s⟩ := lock_bounds hr f
  exact h.increasing q s (hw.2.2 (g.increasing p r hg))

/-- A rank as a function of one end comparison. A positive choice
selects the terminal contact, or the choice is already fixed. -/
structure Ranks where
  first : Bool → ℕ
  last : ℕ
  positive : first true = last ∨ first true = first false

def Ranks.cost (u : Ranks) (b : Bool) := max (u.first b) u.last

theorem Ranks.lower (u : Ranks) {i j : Bool} (h : i = true → j = true) :
    u.cost j ≤ u.cost i := by
  cases i with
  | true => rw [h rfl]
  | false =>
    cases j with
    | false => exact le_rfl
    | true =>
      unfold Ranks.cost
      rcases u.positive with e|e
      · rw [e, max_self]
        exact le_max_right _ _
      · rw [e]

def Strong (a : ℕ) (u v : Ranks) (l r : Bool) :=
  u.cost l + v.cost r + 1 < a

def WeakStart (a : ℕ) (u v : Ranks) (l r : Bool) :=
  u.first l + v.first r + 1 < a

theorem strong_weak {a : ℕ} {u v : Ranks} {l r : Bool}
    (h : Strong a u v l r) : WeakStart a u v l r := by
  unfold Strong Ranks.cost at h
  unfold WeakStart
  omega

/-- Necessity of the stronger rank inequality from a common origin p
of a width-b tile at the current and terminal probes. -/
theorem common_start {W p a b : ℕ} {u v : Ranks} {l r : Bool}
    (small : W < a*b) (left : u.first l * b ≤ p) (left' : u.last * b ≤ p)
    (right : p + b + v.first r * b ≤ W) (right' : p + b + v.last * b ≤ W) :
    Strong a u v l r := by
  have first : u.cost l * b ≤ p := by
    unfold Ranks.cost
    rcases Nat.le_total (u.first l) u.last with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have second : p + b + v.cost r * b ≤ W := by
    unfold Ranks.cost
    rcases Nat.le_total (v.first r) v.last with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have bound : (u.cost l + v.cost r + 1) * b < a*b := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  exact Nat.lt_of_mul_lt_mul_right bound

/-- The first flag is false for a blank line or addressed dummy. -/
def rankGate (enabled : Bool) (a : ℕ) (u v : Ranks) (l r : Lit ι) : Gate ι where
  left := l
  right := r
  test x y := enabled = true ∧ Strong a u v x y
  increasing := by
    intro i j k m h g old
    have f := u.lower h
    have e := v.lower g
    have b := old.2
    unfold Strong at b
    refine ⟨old.1, ?_⟩
    unfold Strong
    omega

theorem rankGate_iff {enabled : Bool} {a : ℕ} {u v : Ranks} {l r : Lit ι}
    (accepted : enabled = true → WeakStart a u v (l.eval z) (r.eval z) →
      Strong a u v (l.eval z) (r.eval z)) :
    (rankGate enabled a u v l r).on z ↔
      enabled = true ∧ WeakStart a u v (l.eval z) (r.eval z) :=
  ⟨fun h => ⟨h.1,strong_weak h.2⟩, fun h => ⟨h.1,accepted h.1 h.2⟩⟩

end PalletLoading.Cells
