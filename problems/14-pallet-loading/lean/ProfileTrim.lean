import SampleLayers

/-! Removing vertical tiles while preserving a short grid description.
Order the vertical grids by a traversal of the dissection. Keep complete
grids and at most one partial grid. A partial grid needs at most one
extra row. -/

namespace PalletLoading.Support.Sampling.Progression
open AxisChange

variable {W H a b c k l j : ℕ}

theorem GridPlan.empty : GridPlan a b W H 1 0 0 := by
  have zero : GridPlan a b 0 0 1 0 0 := by
    simpa [size] using GridPlan.grid (a:=a) (b:=b) false 0 0
  exact zero.pad (Nat.zero_le _) (Nat.zero_le _)

theorem GridPlan.erase_vertical (g : GridPlan a b W H c k l) : GridPlan a b W H c k 0 := by
  induction g with
  | grid o c r =>
    cases o
    · exact GridPlan.grid false c r
    · exact GridPlan.empty
  | beside _ _ x y => exact x.beside y
  | above _ _ x y => exact x.above y
  | pad _ w h p => exact p.pad w h

private theorem trim_grid {r : ℕ} (le : j≤c*r) :
    ∃ z≤2, GridPlan a b (c*a) (r*b) z 0 j := by
  by_cases zero : c=0
  · rw [zero,zero_mul] at le
    rw [Nat.eq_zero_of_le_zero le]
    exact ⟨1,by decide,GridPlan.empty⟩
  have pos := Nat.pos_of_ne_zero zero
  have eq := Nat.div_add_mod j c
  have top : GridPlan a b (c*a) (j/c*b) 1 0 (c*(j/c)) := GridPlan.grid true c (j/c)
  by_cases full : j%c=0
  · rw [full,add_zero] at eq
    have bound := Nat.le_of_mul_le_mul_left (eq.le.trans le) pos
    rw [eq] at top
    exact ⟨1,by decide,top.pad le_rfl (Nat.mul_le_mul_right b bound)⟩
  have bound : j/c+1≤r := by
    apply le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_left c (Nat.lt_succ_iff.mp bad)
    omega
  have last : GridPlan a b (c*a) b 1 0 (j%c) := by
    have t : GridPlan a b (j%c*a) (1*b) 1 0 (j%c*1) := GridPlan.grid true (j%c) 1
    rw [one_mul,mul_one] at t
    exact t.pad (Nat.mul_le_mul_right a (Nat.mod_lt _ pos).le) le_rfl
  have total := top.above last
  rw [eq,← Nat.succ_mul] at total
  exact ⟨2,by decide,total.pad le_rfl (Nat.mul_le_mul_right b bound)⟩

theorem GridPlan.trim_vertical (p : GridPlan a b W H c k l) (want : j≤l) :
    ∃ z≤c+1, GridPlan a b W H z k j := by
  induction p generalizing j with
  | grid o c r =>
    cases o
    · change j≤0 at want
      rw [Nat.eq_zero_of_le_zero want]
      exact ⟨1,by decide,GridPlan.grid false c r⟩
    · exact trim_grid want
  | @beside W H U c d k l K L p q left right =>
    rcases le_or_gt j l with h|h
    · obtain ⟨z,cost,g⟩ := left h
      exact ⟨z+d,by omega,g.beside q.erase_vertical⟩
    · obtain ⟨z,cost,g⟩ := right (j:=j-l) (by omega)
      rw [← Nat.add_sub_of_le h.le]
      exact ⟨c+z,by omega,p.beside g⟩
  | @above W H V c d k l K L p q left right =>
    rcases le_or_gt j l with h|h
    · obtain ⟨z,cost,g⟩ := left h
      exact ⟨z+d,by omega,g.above q.erase_vertical⟩
    · obtain ⟨z,cost,g⟩ := right (j:=j-l) (by omega)
      rw [← Nat.add_sub_of_le h.le]
      exact ⟨c+z,by omega,p.above g⟩
  | pad _ w h ih =>
    obtain ⟨z,cost,g⟩ := ih want
    exact ⟨z,cost,g.pad w h⟩

#print axioms GridPlan.erase_vertical
#print axioms GridPlan.trim_vertical
end PalletLoading.Support.Sampling.Progression
