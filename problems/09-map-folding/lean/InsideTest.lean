import GapChain
import CancellationTest

/-! Necessity of the interior test, and the two-gap conclusion
for prescribed choices of end and lowest branch. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p e : Nat}

theorem Tip.interior_iff (s : r.Tip i) (a : r.Active) (b : i<j) (u : j<r.len) :
    (r.sectionAt (i+1) j).Active ↔ r.InsideZero i j := by
  refine ⟨?_,fun d => d.active a b u s⟩
  intro h k l v p
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show i+1≤k from l)
  subst k
  have hl := h n (by rw [section_size];omega) p
  have hh := a _ (by omega : i+1+n<r.len) p
  have level0 : r.level (i+1)=r.base (i+1) := by
    rw [level_step,mark_zero ((is_pulse r i).mpr s.pulse),Int.add_zero,
      (s.ground a).2,base,← s.pulse,(s.ground a).1]
    rfl
  have y : (r.sectionAt (i+1) j).level n = r.level (i+1+n) := by
    rw [rest_level,level0,sectionAt,level,front_letters]
    rfl
  rw [y] at hl
  change r.level (i+1+n)=r.base (i+1+n)-2*(r.paint (i+1+n)*total ((r.rest (i+1)).signal n) n) ∧
    total ((r.rest (i+1)).signal n) (j-(i+1))=(if r.dir (i+1+n) then -r.weight (i+1+n) else 0) at hl
  have m : r.paint (i+1+n)*total (r.signal (i+1+n)) (i+1+n) =
      r.paint (i+1+n)*total ((r.rest (i+1)).signal n) n := by omega
  have z := congrArg (fun t => r.paint (i+1+n)*t) m
  simp only [← Int.mul_assoc,unit_paint,Int.one_mul] at z
  have e := r.total_rest (i+1) n n
  have f := r.total_rest (i+1) n (j-(i+1))
  rw [Nat.add_sub_of_le b] at f
  rw [← balanced_iff,← balanced_iff,BalancedAt,BalancedAt,
    if_neg (by omega : ¬i+1+n<i+1),if_pos (by omega : i+1+n<j)]
  omega

theorem Residual.for_terminal (d : r.Residual) (edge : e=0 ∨ e=r.len-1)
    (ne : ¬r.Tip e) (t : r.Twig p) (h : r.touch e p) :
    ∃ x q k y i j, r.GapChain e x q k y p i j ∧ r.SameGap q k := by
  have top : r.OuterBranch e := by
    rcases edge with w|w <;> subst e
    · exact d.toCore.first_outer ne
    exact d.toCore.last_outer ne
  obtain ⟨m,i,j,q,k,w,v,o,z,a,b⟩ := d.far_link top t h
  have s := t.leaves j v.last v.out
  obtain ⟨x,l,r1,r2,r3,g⟩ := z.before d.toCore t top edge s a
  obtain ⟨y,u,s1,s2,s3,n⟩ := z.after d.toCore t s b
  refine ⟨x,q,k,y,i,j,⟨z,edge,top,t,l,u,r1,r2,s1,s2,r3,s3,g,n,?_,⟨m,w,v,o⟩,a,b⟩,fun _ tip => z.gap d.toCore s tip⟩
  have h1 := (r2.trans z.above).diff
  have h2 := s2.diff
  exact ⟨fun w => Nat.lt_of_not_ge fun z1 => g.same n t d.toCore s u w (by omega),
    fun w => Nat.lt_of_not_ge fun z1 => n.same g t d.toCore s l w (by omega)⟩


#print axioms Tip.interior_iff
#print axioms Residual.for_terminal

end Morgan.Bank.Road
