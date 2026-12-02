import Std
namespace Adam.SeparatorMarks

variable {V : Type} [DecidableEq V]

-- Projection of a marked output to the two B-runs immediately before x and y.
-- Both the exceptional output and the normal competitor have the mark at y.
structure Runs (V : Type) where
  beforeX : List V
  beforeY : List V

def special (b₀ b₁ : V) (middle : List V) : Runs V :=
  ⟨middle ++ [b₁], [b₀]⟩

def normal (r q : List V) : Runs V := ⟨r,q⟩

def follows (E : V → V → Bool) : List V → Prop
  | u :: v :: tail => E u v = true ∧ follows E (v :: tail)
  | _ => True

theorem lastEdge (E : V → V → Bool) (middle : List V) (b₀ b₁ : V)
    (h : follows E (middle ++ [b₁,b₀])) : E b₁ b₀ = true := by
  induction middle with
  | nil => exact h.1
  | cons t ts ih =>
    apply ih
    cases ts <;> exact h.2

theorem noSplit (E : V → V → Bool) (b₀ b₁ : V) (missing : E b₁ b₀ = false)
    (middle r q : List V) (directed : follows E (r ++ q)) :
    special b₀ b₁ middle ≠ normal r q := by
  intro eq
  have hx := congrArg Runs.beforeX eq
  have hy := congrArg Runs.beforeY eq
  change middle ++ [b₁] = r at hx
  change [b₀] = q at hy
  subst r; subst q
  have endEdge := lastEdge E middle b₀ b₁ (by simpa [List.append_assoc] using directed)
  simp_all

-- The first available missed I_x vertex outside I_y has priority.
def preferred (ix iy p : List V) : Option V :=
  match (ix.filter (fun v => !(iy.contains v) && !(p.contains v))) with
  | v :: _ => some v
  | [] => (ix.filter (fun v => !(p.contains v))).head?

theorem priority (ix iy p : List V) (w v : V)
    (wx : w ∈ ix) (wy : w ∉ iy) (wp : w ∉ p) (picked : preferred ix iy p = some v) :
    v ∉ iy := by
  let candidates := ix.filter (fun z => !(iy.contains z) && !(p.contains z))
  have hw : w ∈ candidates := by simp [candidates,wx,wy,wp]
  cases hc : candidates with
  | nil => simp [hc] at hw
  | cons u rest =>
    have hu : u ∈ candidates := hc ▸ List.mem_cons_self
    change u ∈ ix.filter _ at hu
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hu
    have eq : u = v := by
      unfold preferred at picked
      change ix.filter (fun v => !(iy.contains v) && !(p.contains v)) = u :: rest at hc
      rw [hc] at picked
      exact Option.some.inj picked
    subst v
    intro mem
    have hc' : iy.contains u = true := by simpa using mem
    simp_all

theorem noInsertion (b₀ b₁ w v : V) (ix middle q : List V)
    (wx : w ∈ ix) (outside : w ∉ [b₀,b₁])
    (pick : preferred ix [b₀,b₁] q = some v) :
    special b₀ b₁ middle ≠ normal [v] q := by
  intro eq
  have hx := congrArg Runs.beforeX eq
  have hy := congrArg Runs.beforeY eq
  change middle ++ [b₁] = [v] at hx
  change [b₀] = q at hy
  subst q
  have hv : v ∉ [b₀,b₁] := priority ix _ _ w v wx outside (by simp_all) pick
  have hm : b₁ ∈ [v] := hx ▸ List.mem_append_right _ List.mem_cons_self
  simp_all

#print axioms noSplit
#print axioms noInsertion
end Adam.SeparatorMarks
