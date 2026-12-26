import ShortenCore
import GateFlow

/-! For a proper internal shortcut, applying the two wall counts before and after contraction gives the required signed pulse charge. No balance condition on the replaced substring is imposed. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem Clip.same_closing (d : r.Clip i j) (a : Bool) :
    (r.clipped i j).closing a = r.closing a := by
  have z : takeIndex i j 0=0 := if_pos (Nat.zero_le _)
  change (if r.wall (takeIndex i j 0) a < r.wall (takeIndex i j (r.clipped i j).len) a
    then r.chart.side (takeIndex i j 0) else -r.chart.side (takeIndex i j 0)) = _
  rw [z,d.last_index]
  rfl

theorem Clip.signed (d : r.Clip i j) (c : r.Core) (f : (r.clipped i j).Core)
    (v : turn (r.letters i (j-i))=riseOf (r.read i j)) :
    flow (r.dir i) (r.letters i (j-i))=unit (r.dir i) (r.read i j) := by
  have t := d.dist
  have e := (c.open_charge.trans (d.same_closing false).symm).trans f.open_charge.symm
  have q : (r.clipped i j).dir 0 = r.dir 0 :=
    congrArg r.dir (show takeIndex i j 0=0 from if_pos (Nat.zero_le _))
  have z : DiskWords.step (r.dir i) (r.read i j) = r.dir j := by rw [read,glyph_run]
  rw [q,clip_word,section_word (by omega : i≤j) d.last] at e
  simp only [flow_app,turn_app,letters_run,Nat.zero_add,Nat.add_sub_of_le (show i≤j by omega),
    turn_cons,show turn []=0 from rfl,flow,DiskWords.run_cons,DiskWords.run_nil,z,v] at e
  omega

theorem Sealed.use_clip (s : r.Sealed i j) (d : r.Clip i (j+1)) (c : r.Core)
    (l : 0<i) (h : j+1<r.len) (x : r.straight i) (y : r.straight j)
    (v : turn (r.letters i (j+1-i))=riseOf (r.read i (j+1)))
    (m : r.read i (j+1)<2 → r.dir i=false)
    (ih : ActiveBefore r.len) : r.Paper := by
  have t := d.dist
  have b := s.core d c l h x y v
  have e := d.signed c b v
  have a := s.section_active c.active (by omega) d.last x
  have f := ih _ (show (r.sectionAt i (j+1)).len < r.len by rw [section_size];omega)
    (c.good.sectionAt (by omega) d.last) a
  apply d.used _ x y c.good c.active ih
  have level0 := s.start c.active (by omega) d.last x
  by_cases w : r.read i (j+1)<2
  · have u := m w
    rw [u] at e
    exact flat_replace (by simp [level0,base,u]) w (v.trans (mark_zero w)) e f
  have z : unit (r.dir i) (r.read i (j+1))=0 := if_neg w
  have y0 : (r.sectionAt i (j+1)).dir 0 = r.dir i := rfl
  have q := f.perfect (by rw [y0,section_lets,e,z])
  rw [section_lets,show (r.sectionAt i (j+1)).base 0 = r.base i from rfl] at q
  refine ⟨v,?_⟩
  rw [marks,if_neg w,marks,level0]
  exact q

theorem Sealed.flatten (s : r.Sealed i j) (d : r.Clip i (j+1)) (c : r.Core)
    (l : 0<i) (h : j+1<r.len) (x : r.straight i) (y : r.straight j)
    (u : r.dir i=false) (w : r.dir j=false) (ih : ActiveBefore r.len) : r.Paper := by
  have := d.dist
  have a := s.start c.active (by omega) d.last x
  have b := s.finish c.active (by omega) d.last y w
  have z : r.read i (j+1)<2 := (is_mark r i _).mpr (u.trans (w.symm.trans y))
  exact s.use_clip d c l h x y
    ((d.dual_terminal x y (by simp [a,base,u,b])).trans (mark_zero z).symm) (fun _ => u) ih

#print axioms Sealed.use_clip
#print axioms Sealed.flatten

end Morgan.Bank.Road
