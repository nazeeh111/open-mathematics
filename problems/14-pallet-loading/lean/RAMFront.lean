import RAMArithmetic

/-! A single register program returning the arithmetic result and
the guarded normalized waste parameter. -/

namespace PalletLoading.Waste.RAM

/-- The coefficient comes from simple addition of the expression
sizes, with no credit for common subexpressions or short-circuiting. -/
def rank (L : ℕ) := 200000000000*(L+1)

def front (A B a b n : ℕ) :=
  let P := (initial A B a b n).normalize
  let k := (imm 1).hi P.slack
  P.calculate.pair k

theorem front_val (A B a b n : ℕ) :
    (front A B a b n).val=(kernel A B a b n, parameter A B a b n) := by
  let P := (initial A B a b n).normalize
  change (P.calculate.val,((imm 1).hi P.slack).val)=_
  rw [Reg.calculate_val,Reg.hi_val,Reg.slack_val]
  unfold P
  rw [Reg.normalize_val,initial_val]
  rfl

private theorem result_bounds {k j : ℕ} (r : Reg (Outcome × ℕ) k) (le : k≤j) :
    r.trace.steps≤cap j ∧ Fits (cap j) r.trace.peak ∧
    Fits j (mag r.val.1) ∧ Fits j r.val.2 := by
  have h : Fits j (max (mag r.val.1) r.val.2) := r.out.up le
  exact ⟨r.time.trans (cap_mono le),r.space.up (cap_mono le),
    h.down (le_max_left _ _),h.down (le_max_right _ _)⟩

theorem front_limit (A B a b n : ℕ) :
    let q := front A B a b n
    let L := inputBits A B a b n
    q.trace.steps≤cap (rank L) ∧ Fits (cap (rank L)) q.trace.peak ∧
    Fits (rank L) (mag (kernel A B a b n)) ∧ Fits (rank L) (parameter A B a b n) := by
  simpa only [front_val] using result_bounds (j:=rank (inputBits A B a b n))
    (front A B a b n) (by unfold rank; omega)

#print axioms front_val
#print axioms front_limit
end PalletLoading.Waste.RAM
