import VisitInterior
import TerminalMask

/-! The two recorded terminals of a visit on page zero contribute
opposite phases and have equal membership in the interval between
the exposed X walls. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m q u x y v : Nat}

theorem EndFamily.not_leaf (f : r.EndFamily p) (c : r.Core) : ¬r.Tip p := by
  intro g
  have := c.bound
  rcases f.shape with ⟨e,t⟩|⟨e,t⟩|⟨_,t,_⟩
  · subst p;exact g.none _ (by omega) t.2.1.1.1
  · subst p;exact g.none _ c.ends.1 t.2.1.1.1
  exact g.none _ c.ends.1 t.1.1

theorem AtArm.borders (d : r.AtArm p m i x) :
    r.lo m≤r.wall x false ∧ r.wall x false≤r.hi m := by
  rcases d with ⟨_,h⟩|d
  · rw [h,lo,hi];omega
  have := within_wall d.nested false
  omega

theorem Roof.excluded (h : r.Roof p m) (f : r.EndFamily p) (c : r.Core)
    (t : r.Twig q) (l : k<r.len) (w : r.transit q k)
    (e : q≠p) (page : q%2=p%2) (a : limb q u) (b : limb k x) (_d : r.contains u x)
    (r1 : r.contains u m) : r.mask x=0 := by
  have z : x≠m := by
    have s : k≠p := by rintro rfl; exact f.not_leaf c (t.leaves _ l w)
    exact b.disjoint h.wing (w.1.symm.trans page) s
  have n : ¬r.contains m x := by
    intro v
    have s := c.good.thread t.within l h.within t.pulse w a h.wing b r1 v
      page h.pulse
    exact f.not_leaf c (t.leaves _ h.within
      (c.good.compare_arm t.within h.within l t.pulse w s e a h.wing r1))
  have r2 := mt (through_wall (a:=false) c.good (h.wing.bound h.within)
    (b.bound l) (Ne.symm z)).mp n
  have r3 := h.left.borders
  have r4 := h.right.borders
  have g1 := c.good.ne (a:=false) (b:=false) (b.bound l) (h.wing.bound h.within) (.inl z)
  have g2 := c.good.ne (a:=false) (b:=true) (b.bound l) (h.wing.bound h.within) (.inr (by decide))
  unfold inside at r2
  unfold lo hi at r3 r4
  unfold mask bit
  split <;> split <;> omega

theorem InsidePass.mask_eq (v : r.InsidePass q u i j) (t : r.Twig q)
    (c : r.Core) (a : limb q u) (even : i%2=0) :
    r.mask (i+1)=r.mask j := by
  obtain ⟨p,m,h,f⟩ := c.terminal_arm
  have b := Nat.lt_trans v.lt v.last
  have e : q≠p := by
    intro z
    subst q
    obtain ⟨l,w⟩ := v.internal t c
    have := f.outside c (t.leaves _ b v.into) (t.leaves _ v.last v.out) l w b
      (t.port c b v.into).1
    have := v.lt
    omega
  have page := (v.into.1.trans even).trans h.even.symm
  have ne := a.disjoint h.wing page e
  have x := (v.left.resolve_left (fun z => v.into.diff z.1)).2
  have y := (v.right.resolve_left (fun z => v.out.diff z.1)).2
  by_cases z : r.contains u m
  · rw [h.excluded f c t b v.into e page a (.inr rfl) x z,
      h.excluded f c t v.last v.out e page a (.inl rfl) y z]
  have same (k v : Nat) (s : r.AtArm p m k v) (l : v≤r.len) :
      bit (r.wall (i+1) false) (r.wall v false)=bit (r.wall j false) (r.wall v false) := by
    have n : ¬r.contains u v :=
      fun d => z ((s.upper c.good t.within t.pulse a page.symm d).resolve_left ne)
    have x1 := within_wall x false
    have y1 := within_wall y false
    have n1 : ¬inside (r.wall u false) (r.wall u true) (r.wall v false) := by
      by_cases w : u=v
      · subst v;unfold inside;omega
      exact mt (through_wall (a:=false) c.good (a.bound t.within) l w).mp n
    unfold lo hi at x1 y1
    unfold inside at n1
    unfold bit
    split <;> split <;> omega
  rw [mask,mask,same _ _ h.left (Nat.zero_le _),same _ _ h.right (Nat.le_refl _)]

#print axioms InsidePass.mask_eq

end Morgan.Bank.Road
