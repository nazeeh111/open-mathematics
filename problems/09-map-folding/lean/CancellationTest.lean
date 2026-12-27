import CancelSection

/-! For a block starting at a leaf the two boundary equalities characterize
activity of the restricted order. The shortcut itself is irrelevant to this test. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem Tip.active_iff (x : r.Tip i) (a : r.Active) (b : i≤j) (u : j<r.len) :
    (r.sectionAt i (j+1)).Active ↔ r.Cancelled i j := by
  refine ⟨?_,fun d => d.section_active a b u x⟩
  intro h k l v p
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le l
  subst k
  have hl := h n (by rw [section_size];omega) p
  have hh := a _ (by omega : i+n<r.len) p
  have level0 : r.level i=r.base i := by simp [base,(x.ground a).1,(x.ground a).2]
  have y : (r.sectionAt i (j+1)).level n = r.level (i+n) := by
    rw [rest_level,level0,sectionAt,level,front_letters]
    rfl
  rw [y] at hl
  change r.level (i+n)=r.base (i+n)-2*(r.paint (i+n)*total ((r.rest i).signal n) n) ∧
    total ((r.rest i).signal n) (j+1-i)=(if r.dir (i+n) then -r.weight (i+n) else 0) at hl
  have m : r.paint (i+n)*total (r.signal (i+n)) (i+n) =
      r.paint (i+n)*total ((r.rest i).signal n) n := by omega
  have z := congrArg (fun t => r.paint (i+n)*t) m
  simp only [← Int.mul_assoc,unit_paint,Int.one_mul] at z
  have e := r.total_rest i n n
  have f := r.total_rest i n (j+1-i)
  rw [Nat.add_sub_of_le (by omega : i≤j+1)] at f
  rw [BalancedAt,BalancedAt,if_neg (by omega : ¬i+n<i),if_pos (by omega : i+n<j+1)]
  omega

#print axioms Tip.active_iff

end Morgan.Bank.Road
