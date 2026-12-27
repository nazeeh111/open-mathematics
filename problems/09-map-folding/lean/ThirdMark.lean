import SpanPressure
import InsideTest

/-! A failed visit below an end has at least three nonleaf straight
steps in its interior. A single isolated link cannot block both arms. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q h m x y : Nat}

theorem limb.unique_container (a : limb k x) (b : limb k y)
    (c : r.Core) (l : k<r.len) (f : r.straight k)
    (o : m≤r.len) (u : r.contains x m) (v : r.contains y m) : x=y := by
  have b1 := (c.good.separated l).mp f
  have b2 := c.good.order (i:=m) o
  unfold contains at u v
  unfold Below at b1
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> omega

theorem HitPair.alone (z : r.HitPair e p i j q k)
    (c : r.Core) (u : r.OuterBranch e) (edge : e=0 ∨ e=r.len-1)
    (t : r.Twig p) (s : r.Tip i) (w : r.Tip j) (o : p<i ∨ j<p)
    (no : ∀ h, i<h → h<j → r.straight h → ¬r.Tip h → h=q ∨ h=k) :
    ∃ m, limb p m ∧ r.ClearRange m i j := by
  have face : ∃ y, limb k y ∧ facing q k y := by
    rcases Nat.lt_or_gt_of_ne z.link.1.diff with l|l
    · exact ⟨k,.inl rfl,.inl ⟨l,rfl⟩⟩
    exact ⟨k+1,.inr rfl,.inr ⟨l,rfl⟩⟩
  obtain ⟨y,b,f⟩ := face
  obtain ⟨m,a,n⟩ := z.finish.both b
  refine ⟨m,a,?_⟩
  intro h h1 h2 h3
  by_cases tip : r.Tip h
  · exact tip.zero _ (a.bound t.within)
  have l : i<h := by
    have : i≠h := by rintro rfl;contradiction
    omega
  have r1 : h<j := by
    have : j≠h := by rintro rfl;contradiction
    omega
  have g : r.transit e h := by
    rcases no h l r1 h3 tip with d|d <;> subst h
    · exact z.start
    exact z.start.trans z.link.1
  apply Classical.byContradiction
  intro nz
  have v := (c.arm_shift u edge t (.inr (z.start.trans z.above))
    a s w o l r1 h3 nz).resolve_left (fun t1 => no_self _ _ (g.trans t1))
  obtain ⟨q1,k1,x,y1,z1,d1,c1,b1,change⟩ := v
  have eq1 : q1=q := by
    have noTip : ¬r.Tip q1 := fun v => v.none _ t.within z1.above
    exact (no q1 z1.qleft z1.qright z1.qmark noTip).resolve_right (by
      intro a1; exact Bool.noConfusion (z1.qsign.symm.trans ((congrArg r.dir a1).trans z.ksign)))
  have eq2 : k1=k := by
    have noTip : ¬r.Tip k1 := fun v => v.none _ t.within z1.finish
    exact (no k1 z1.kleft z1.kright z1.kmark noTip).resolve_left (by
      intro a1; exact Bool.noConfusion (z1.ksign.symm.trans ((congrArg r.dir a1).trans z.qsign)))
  subst q1 k1
  have e1 := b.unique_container d1.foot c d1.lower z.kmark (a.bound t.within) n c1
  subst y1
  exact d1.away c (z.bare c w no) z.qsign (Nat.lt_trans r1 w.within) h3 b1 change f

theorem InsidePass.third_branch (v : r.InsidePass p m i j) (d : r.Residual)
    (u : r.OuterBranch e) (edge : e=0 ∨ e=r.len-1) (t : r.Twig p)
    (a : limb p m) (b : r.freePair i j) (z : r.HitPair e p i j q k) :
    ∃ h, i<h ∧ h<j ∧ r.straight h ∧ ¬r.Tip h ∧ h≠q ∧ h≠k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,w,p1⟩ := z.alone d.toCore u edge t
    (t.leaves _ (Nat.lt_trans v.lt v.last) v.into) (t.leaves _ v.last v.out)
    v.off (fun h l r1 s n => by
      by_cases a1 : h=q
      · exact .inl a1
      exact .inr (Classical.byContradiction fun b1 => no ⟨h,l,r1,s,n,a1,b1⟩))
  exact v.either_arm d t a w b p1

#print axioms InsidePass.third_branch

end Morgan.Bank.Road
