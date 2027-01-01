import CellClauses

/-!
Executable specialization of the clause compiler to interior probes.
The assignment domain can be arbitrarily large, but one invocation
uses at most four local comparisons.
-/
namespace PalletLoading.Cells
variable {ι : Type*}

instance [DecidableEq ι] (a b : Axis ι) (z : Assignment ι) : Decidable (a.Valid b z) :=
  decidable_of_iff
    ((a.slot false z).toNat + (a.slot true z).toNat + a.charge =
        a.value z false + a.value z true ∧
     (∀ t, a.dummy t = true → a.slot t z = false) ∧
     (∀ t, a.present t = false → a.slot t z = false) ∧
     (∀ s, (b.side s).key ≠ none → ∀ t, b.available s t = false →
        a.slot t z = (s && a.present t)))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.count,h.extra,h.absent,h.pin⟩⟩

instance (a b : Axis ι) (c : ℕ) (z : Assignment ι) : Decidable (Probe a b c z) := by
  unfold Probe
  infer_instance

instance [DecidableEq ι] (a b : Axis ι) (c : ℕ) (z : Assignment ι) :
    Decidable (Pass a b c z) :=
  decidable_of_iff (a.Valid b z ∧ b.Valid a z ∧ Probe a b c z)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.first,h.second,h.product⟩⟩

def Lit.vars (l : Lit ι) : List ι :=
  match l with
  | .fixed _ => []
  | .choice i _ => [i]

def Axis.vars (a : Axis ι) := (a.side false).vars ++ (a.side true).vars

theorem Axis.same_vars {a : Axis ι} {w z : Assignment ι}
    (h : OnKeys a.vars w z) : a.Same w z := by
  intro s
  have h' : ∀ i ∈ (a.side s).vars, w i = z i := by
    intro i hi
    apply h
    cases s
    · exact List.mem_append.mpr (Or.inl hi)
    · exact List.mem_append.mpr (Or.inr hi)
  unfold Axis.pick
  cases e : a.side s with
  | fixed => rfl
  | choice i b =>
    rw [e] at h'
    simp only [Lit.eval,h' i List.mem_cons_self]

def localProbe [DecidableEq ι] (a b : Axis ι) (c : ℕ) (z : Assignment ι) :=
  decide (Pass a b c z)

def clauses [DecidableEq ι] (a b : Axis ι) (c : ℕ) :=
  compile (a.vars ++ b.vars) (localProbe a b c)

theorem probe_uses [DecidableEq ι] (a b : Axis ι) (c : ℕ) :
    Uses (a.vars ++ b.vars) (localProbe a b c) := by
  intro w z h
  have hw : OnKeys a.vars w z := fun i hi => h i (List.mem_append.mpr (Or.inl hi))
  have hz : OnKeys b.vars w z := fun i hi => h i (List.mem_append.mpr (Or.inr hi))
  have e : Pass a b c w ↔ Pass a b c z := by
    constructor
    · exact fun p => p.move (Axis.same_vars hw) (Axis.same_vars hz)
    · exact fun p => p.move (Axis.same_vars fun i hi => (hw i hi).symm)
        (Axis.same_vars fun i hi => (hz i hi).symm)
  simp only [localProbe, e]

/-- The executable list of missing pairs accepts exactly the probe. -/
theorem clauses_exact [DecidableEq ι] (a b : Axis ι) (c : ℕ) (z : Assignment ι) :
    check (clauses a b c) z = true ↔ Pass a b c z := by
  have h : Binary (fun v => localProbe a b c v = true) := by
    simpa only [localProbe,decide_eq_true_eq] using binary_probe a b c
  exact (compile_iff (probe_uses a b c) h z).trans (by simp [localProbe])

theorem probe_width (a b : Axis ι) : (a.vars ++ b.vars).length ≤ 4 := by
  have one (l : Lit ι) : l.vars.length ≤ 1 := by cases l <;> simp [Lit.vars]
  simp only [Axis.vars,List.length_append]
  exact Nat.add_le_add
    (Nat.add_le_add (one (a.side false)) (one (a.side true)))
    (Nat.add_le_add (one (b.side false)) (one (b.side true)))

end PalletLoading.Cells
