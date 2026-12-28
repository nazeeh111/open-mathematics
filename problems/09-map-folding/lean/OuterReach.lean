import WiderBranch

/-! A nonzero cut on the side away from a step certifies a strict descendant. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y h : Nat}

theorem reaches_left (nz : r.wind p k≠0) (h : p<k) :
    ∃ u, u<p ∧ r.transit k u := by
  apply Classical.byContradiction
  intro no
  have z : total (r.signal k) p=0 := no_contribution (fun j h q => no ⟨j,h,q⟩)
  apply nz
  rw [wind,crossing,if_neg (by omega),z,Int.mul_zero]

theorem reaches_right (nz : r.wind (p+1) k≠0) (h : k<p) (u : p<r.len) :
    ∃ v, p<v ∧ v<r.len ∧ r.transit k v := by
  apply Classical.byContradiction
  intro no
  have d : ∀ n, p<n → n≤r.len → total (r.signal k) (p+1)=total (r.signal k) n := by
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro g h
      by_cases eq : p=n
      · subst n;rfl
      have z : ¬r.transit k n := fun q => no ⟨n,by omega,h,q⟩
      rw [total_step (r.signal k) n,signal_off z,Int.add_zero]
      exact ih (by omega) (by omega)
  apply nz
  rw [wind,crossing,if_pos (by omega),d _ u (Nat.le_refl _),
    Int.sub_self,Int.mul_zero]

#print axioms reaches_right

end Morgan.Bank.Road
