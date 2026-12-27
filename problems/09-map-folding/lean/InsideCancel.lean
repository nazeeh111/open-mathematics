import ArmPressure

/-! The interior may be active even when adjoining the two leaf steps
destroys activity. Weave the interior first, expose its two neighbours,
then use the charge identity for the original physical shortcut. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}



def InsideZero (r : Road) (i j : Nat) :=
  ∀ k, i<k → k<j → r.straight k → r.wind (i+1) k=0 ∧ r.wind j k=0

theorem InsideZero.active (d : r.InsideZero i j) (a : r.Active) (l : i<j)
    (b : j<r.len) (s : r.Tip i) : (r.sectionAt (i+1) j).Active := by
  intro k u p
  change k < j-(i+1) at u
  have f : r.straight (i+1+k) := p
  have q := a _ (by omega : i+1+k<r.len) f
  obtain ⟨h,w⟩ := d _ (by omega : i<i+1+k) (by omega) f
  rw [← balanced_iff,BalancedAt,if_neg (by omega : ¬i+1+k<i+1)] at h
  rw [← balanced_iff,BalancedAt,if_pos (by omega : i+1+k<j)] at w
  have e := r.total_rest (i+1) k k
  have z := r.total_rest (i+1) k (j-(i+1))
  rw [h,Int.zero_add] at e z
  rw [Nat.add_sub_of_le l,w] at z
  have level0 : r.level (i+1)=r.base (i+1) := by
    rw [level_step,mark_zero ((is_pulse r i).mpr s.pulse),Int.add_zero,
      (s.ground a).2,base,← s.pulse,(s.ground a).1]
    rfl
  have same : (r.sectionAt (i+1) j).level k = r.level (i+1+k) := by
    rw [rest_level,level0,sectionAt,level,front_letters]
    rfl
  rw [same]
  rw [e,z] at q
  exact q

theorem Tip.surround (s : r.Tip i) (t : r.Tip j) (a : r.Active)
    (l : i+1<j) (f : (r.sectionAt (i+1) j).Paper) :
    (r.sectionAt i (j+1)).Paper := by
  obtain ⟨u,w,v⟩ := f
  have b1 := (s.ground a).1
  have b2 : r.dir (i+1)=false := s.pulse.symm.trans b1
  have h := height_bridge l s.pulse
  rw [(s.ground a).2,(t.ground a).2] at h
  have h1 := (is_pulse r i).mpr s.pulse
  have h2 := (is_pulse r j).mpr t.pulse
  let x : Pulse := ⟨1,r.read i (i+1)⟩
  let y : Pulse := ⟨1,r.read j (j+1)⟩
  rw [section_lets,show (r.sectionAt (i+1) j).base 0=1 by
    change r.base (i+1)=1;rw [base,b2];rfl] at v
  refine ⟨[x] ++ (u ++ [y]),?_,?_⟩
  · intro k m
    rcases List.mem_append.mp m with r1|r1
    · rw [List.mem_singleton.mp r1]
      exact ⟨rfl,h1⟩
    rcases List.mem_append.mp r1 with r2|r2
    · exact w _ r2
    rw [List.mem_singleton.mp r2]
    exact ⟨rfl,h2⟩
  rw [section_lets,show (r.sectionAt i (j+1)).base 0=1 by
    change r.base i=1;rw [base,b1];rfl,middle_word r (by omega),
    marks,if_pos h1,marks_app,← h,marks,if_pos h2,marks]
  exact Weave.app (.bare (a:=x) h1) (v.app (.bare (a:=y) h2))

theorem InsideZero.shorten (b : r.InsideZero i j) (d : r.Clip i (j+1))
    (c : r.Core) (l : 0<i) (h : j+1<r.len) (x : r.Tip i) (y : r.Tip j)
    (ih : ActiveBefore r.len) : r.Paper := by
  have t := d.dist
  have p := d.odd
  have v := d.tip_turn c x y
  have e := d.signed c (d.tip_core c l h x y v) v
  have a := b.active c.active (by omega) y.within x
  have g := ih _ (show (r.sectionAt (i+1) j).len < r.len by rw [section_size];omega)
    (c.good.sectionAt (by omega) (by omega)) a
  have f := x.surround y c.active (by omega) g
  obtain ⟨r1,r2⟩ := x.ground c.active
  have q := (y.ground c.active).1
  have w : r.read i (j+1)<2 := (is_mark r i _).mpr (r1.trans (q.symm.trans y.pulse))
  apply d.used _ x.pulse y.pulse c.good c.active ih
  rw [r1] at e
  exact flat_replace r2 w (v.trans (mark_zero w)) e f

#print axioms InsideZero.shorten

end Morgan.Bank.Road
