import ResidualCore

/-! A matching on a subpath can be used at the original height.
Its exposed steps need only have odd height. The slope lemma for
the whole path is what puts every unpaired step at height one. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


def SegmentSupport (r : Road) (i j : Nat) :=
  Supports (marks (r.level i) (r.letters i (j-i)))

theorem Paper.offset {h : Int} (p : r.Paper) (s : pos h = r.dir 0) :
    Supports (marks h r.word) := by
  have v := r.base_pos 0
  have b : (h-r.base 0)%2=0 := by
    unfold pos at v s
    have f := s.trans v.symm
    simp only [decide_eq_decide] at f
    omega
  obtain ⟨u,g,w⟩ := p
  have y := w.adjusted b
  rw [← marks_add,show r.base 0+(h-r.base 0)=h by omega] at y
  apply y.supports
  intro t m
  obtain ⟨q,l,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,l'⟩ := g q l
  refine ⟨?_,l'⟩
  change pos (q.h+(h-r.base 0))=false
  unfold pos
  rw [show (q.h+(h-r.base 0))%2=1 by omega]
  rfl

theorem SegmentSupport.of_paper (h : (r.sectionAt i j).Paper) :
    r.SegmentSupport i j := by
  have s : pos (r.level i) = (r.sectionAt i j).dir 0 := by
    change pos (r.level i) = r.dir (i+0)
    exact r.grade_pos i
  rw [SegmentSupport, ← section_lets]
  exact h.offset s

theorem segment_word (r : Road) (l : i≤j) (u : j≤k) :
    marks (r.level i) (r.letters i (k-i)) =
      marks (r.level i) (r.letters i (j-i)) ++
      marks (r.level j) (r.letters j (k-j)) := by
  have v : r.level j = r.level i + turn (r.letters i (j-i)) := by
    conv => lhs; rw [show j=i+(j-i) by omega]
    rw [rest_level,rest_letters,Nat.add_zero]
  rw [show k-i=(j-i)+(k-j) by omega,letters_split,Nat.add_sub_of_le l,marks_app,v]

theorem SegmentSupport.join (p : r.SegmentSupport i j) (q : r.SegmentSupport j k)
    (l : i≤j) (u : j≤k) : r.SegmentSupport i k := by
  rw [SegmentSupport,segment_word r l u]
  exact Supports.app p q

theorem SegmentSupport.empty (r : Road) (i : Nat) : r.SegmentSupport i i := by
  rw [SegmentSupport,Nat.sub_self,letters,marks]
  exact .nil

theorem SegmentSupport.loose (s : r.straight i → r.dir i=false) :
    r.SegmentSupport i (i+1) := by
  rw [SegmentSupport,show i+1-i=1 by omega,letters,letters,marks]
  split
  · rename_i t
    exact .free ((r.grade_pos i).trans (s ((is_pulse r i).mp t))) t
  exact .nil

theorem Residual.no_segments (d : r.Residual) (v : r.SegmentSupport 0 r.len) :
    False := by
  apply d.noSupport
  simpa only [SegmentSupport,level,letters,show turn []=0 from rfl,
    Int.add_zero,Nat.sub_zero,word] using v

#print axioms Residual.no_segments
end Morgan.Bank.Road
