import PCTable
import TreeRules
import PCQuery
import PCWeight

/-!
The actual bracket words in the universal four-mark group. Each word
is proved square-one before any image or central reduction is taken.
-/

namespace UniversalInvolutionGroup.PC

open ColourDescent

def ix (a : Nat) : Ix := ⟨a % 268, Nat.mod_lt _ (by decide)⟩

theorem ix_val (i : Ix) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def left (k : Ix) : Ix := ix (leftParent k.val)
def right (k : Ix) : Ix := ix (rightParent k.val)

theorem parents (k : Ix) (h : 4 ≤ k.val) :
    (left k).val = leftParent k.val ∧ (right k).val = rightParent k.val ∧
    right k < left k ∧ left k < k ∧
    table.weight (left k) + table.weight (right k) = table.weight k ∧
    table.tail (left k) (right k) = 2^k.val := by
  obtain ⟨i,j,ei,ej,ij,ik,w,t⟩ := table_parent k h
  have e : left k = i := by rw [left,← ei,ix_val]
  have f : right k = j := by rw [right,← ej,ix_val]
  rw [e,f]
  exact ⟨ei,ej,ij,ik,w,t⟩

def stage : Nat → Ix → Atom
  | 0, _ => .e
  | d+1, i =>
    if h : i.val < 4 then .mark ⟨i.val,h⟩
    else .k (stage d (left i)) (stage d (right i))

theorem stage_stable (a b : Nat) (i : Ix) (ha : i.val < a) (hb : i.val < b) :
    stage a i = stage b i := by
  induction a generalizing b i with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [stage,stage]
      by_cases h : i.val < 4
      · simp only [h, ↓reduceDIte]
      · obtain ⟨_,_,lt,lt',_,_⟩ := parents i (by omega)
        have p : (left i).val < i.val := lt'
        have q : (right i).val < (left i).val := lt
        simp only [h, ↓reduceDIte, ih b (left i) (by omega) (by omega),
          ih b (right i) (by omega) (by omega)]

def basis (i : Ix) : G4 := (stage 268 i).val

theorem basis_sq (i : Ix) : square U.mul (basis i) = U.one := (stage 268 i).sq

theorem mark_basis (i : Fin 4) : basis (marks i) = gen i := by
  unfold basis
  rw [stage, dif_pos (show (marks i).val < 4 from i.isLt)]
  rfl

theorem basis_bracket (k : Ix) (h : 4 ≤ k.val) :
    basis k = U.comm (basis (left k)) (basis (right k)) := by
  obtain ⟨_,_,lt,lt',_,_⟩ := parents k h
  have p : (left k).val < k.val := lt'
  have q : (right k).val < (left k).val := lt
  unfold basis
  rw [stage, dif_neg (Nat.not_lt_of_le h),
    stage_stable 267 268 (left k) (by omega) (left k).isLt,
    stage_stable 267 268 (right k) (by omega) (right k).isLt]
  rfl

theorem basis_commutes {j k : Ix} (h : Certificate.allowed j k) :
    U.Commutes (basis j) (basis k) := by
  obtain ⟨e,f,_,_,_,_⟩ := parents j h.1
  rw [basis_bracket _ h.1]
  rcases h.2 with a|a
  · rw [show k = left j from Fin.ext (a.trans e.symm)]
    exact (M.sq_comm_left (basis_sq _) (basis_sq _)).symm
  · rw [show k = right j from Fin.ext (a.trans f.symm)]
    exact (M.sq_comm_right (basis_sq _) (basis_sq _)).symm

theorem basis_generates (x : G4) :
    U.Positive ((List.finRange 268).map basis) x := by
  refine induction_on_marks (U.Positive _) .one ?_ x
  intro y i hy
  exact .snoc hy (List.mem_map.mpr ⟨marks i, all_indices _,mark_basis _⟩)

theorem basis_parents : Parentage U basis table.weight := by
  intro k hk
  have hn : 4 ≤ k.val := by
    by_cases h : k.val < 4
    · have := (table_bounds k).2.2.mpr h; omega
    · omega
  exact ⟨left k,right k,(parents k hn).2.2.2.2.1,(basis_bracket k hn).symm⟩

theorem square_orbit {j k : Ix} (z : Ix) (h : Certificate.allowed j k) :
    square U.mul (U.mul (basis z) (U.mul (U.conj (basis z) (basis k))
      (U.conj (basis z) (basis j)))) = U.one := by
  obtain ⟨E,he,hj,hk⟩ := U.two_elem (basis_sq _) (basis_sq _) (basis_commutes h)
  have hb := M.elementary_orbit he (basis_sq z)
  have hz := U.orbit_self he (basis z)
  exact hb.sq (hb.mul hz (hb.mul (U.orbit_stable he hz hk) (U.orbit_stable he hz hj)))

end UniversalInvolutionGroup.PC
