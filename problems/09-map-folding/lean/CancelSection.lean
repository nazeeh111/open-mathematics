import TipCore

/-! A shortcut test allowing cancellation of descendants on either side of the block. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- Each removed coordinate vanishes at both ends of the block.
Individual descendants may occur outside it. -/
def Cancelled (r : Road) (i j : Nat) :=
  ∀ k, i≤k → k≤j → r.straight k →
    r.BalancedAt i k ∧ r.BalancedAt (j+1) k

theorem Sealed.cancelled (s : r.Sealed i j) (t : j<r.len) : r.Cancelled i j := by
  intro k l u h
  rw [BalancedAt,BalancedAt,if_neg (by omega : ¬k<i),if_pos (by omega : k<j+1)]
  exact ⟨s.early l u t h (Nat.le_refl _),s.late l u h (Nat.lt_succ_self j) t⟩

theorem Cancelled.section_active (d : r.Cancelled i j) (a : r.Active)
    (b : i≤j) (t : j<r.len) (x : r.Tip i) : (r.sectionAt i (j+1)).Active := by
  intro k u p
  change k < j+1-i at u
  have f : r.straight (i+k) := p
  have q := a _ (by omega : i+k<r.len) f
  obtain ⟨l,h⟩ := d _ (Nat.le_add_right i k) (by omega) f
  rw [BalancedAt,if_neg (by omega : ¬i+k<i)] at l
  rw [BalancedAt,if_pos (by omega : i+k<j+1)] at h
  have e := r.total_rest i k k
  have z := r.total_rest i k (j+1-i)
  rw [l,Int.zero_add] at e z
  rw [Nat.add_sub_of_le (by omega : i≤j+1),h] at z
  have level0 : r.level i=r.base i := by simp [base,(x.ground a).1,(x.ground a).2]
  have y : (r.sectionAt i (j+1)).level k = r.level (i+k) := by
    rw [rest_level,level0,sectionAt,level,front_letters]
    rfl
  rw [y]
  rw [e,z] at q
  exact q

theorem Cancelled.shorten (b : r.Cancelled i j) (d : r.Clip i (j+1))
    (c : r.Core) (l : 0<i) (h : j+1<r.len) (x : r.Tip i) (y : r.Tip j)
    (ih : ActiveBefore r.len) : r.Paper := by
  have t := d.dist
  have v := d.tip_turn c x y
  have e := d.signed c (d.tip_core c l h x y v) v
  have a := b.section_active c.active (by omega) d.last x
  have f := ih _ (show (r.sectionAt i (j+1)).len < r.len by rw [section_size];omega)
    (c.good.sectionAt (by omega) d.last) a
  obtain ⟨r1,r2⟩ := x.ground c.active
  have q := (y.ground c.active).1
  have w : r.read i (j+1)<2 := (is_mark r i _).mpr (r1.trans (q.symm.trans y.pulse))
  apply d.used _ x.pulse y.pulse c.good c.active ih
  rw [r1] at e
  exact flat_replace r2 w (v.trans (mark_zero w)) e f

#print axioms Cancelled.shorten
end Morgan.Bank.Road
