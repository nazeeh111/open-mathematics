import BandCore

/-! A shortcut between leaves can start or end at a nonleaf. The charge comes from the two cores and the inner block is checked in the original coordinates. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y : Nat}

structure BandWindow (r : Road) (i j : Nat) : Prop extends r.Window i j where
  left : 0<i
  right : j+1<r.len
  band : r.InBand i j
  zero : ∀ k, i≤k → k≤j → r.straight k → r.wind i k=0

theorem BandWindow.levels (s : r.BandWindow i j) (c : r.Core) :
    r.level i = r.base i ∧ r.level j = 2 - r.base j := by
  have u := s.right
  have q := s.order
  have a := c.active.enter (by omega : i<r.len) s.first
  have b := c.active.leave s.bound s.last
  have f := s.zero i (Nat.le_refl _) q s.first
  have g := s.zero j q (Nat.le_refl _) s.last
  have t := s.equal j q (Nat.le_refl _) s.last
  omega

theorem BandWindow.use_clip (s : r.BandWindow i j) (d : r.Clip i (j+1))
    (c : r.Core) (v : turn (r.letters i (j+1-i))=riseOf (r.read i (j+1)))
    (m : r.read i (j+1)<2 → r.dir i=false)
    (ih : ActiveBefore r.len) : r.Paper := by
  have t := d.dist
  have l := s.left
  have h := s.right
  have x := s.first
  have y := s.last
  have b := d.family_core c l h x y s.band v
  have e := d.signed c b v
  have level0 := (s.levels c).1
  have a := (c.active.block_iff d.last).mpr ((s.toWindow.uniform c.active).mp
    (fun k o u f => (s.zero k o u f).trans (s.zero i (Nat.le_refl _) s.order x).symm))
  have f := ih _ (show (r.sectionAt i (j+1)).len < r.len by rw [section_size];omega)
    (c.good.sectionAt (by omega) d.last) a
  apply d.used _ x y c.good c.active ih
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

theorem BandWindow.flat (s : r.BandWindow i j) (d : r.Clip i (j+1))
    (c : r.Core) (u : r.dir i=false) (w : r.dir j=false) (ih : ActiveBefore r.len) :
    r.Paper := by
  obtain ⟨a,b⟩ := s.levels c
  have z : r.read i (j+1)<2 := (is_mark r i _).mpr (u.trans (w.symm.trans s.last))
  have e : r.level i = r.level j := by simp [a,b,base,u,w]
  exact s.use_clip d c ((d.dual_terminal s.first s.last e).trans (mark_zero z).symm)
    (fun _ => u) ih

theorem BandWindow.nest (s : r.BandWindow i j) (d : r.Clip i (j+1))
    (c : r.Core) (u : r.dir i ≠ r.dir j) (w : r.read i (j+1)=2)
    (ih : ActiveBefore r.len) : r.Paper := by
  have v : turn (r.letters i (j+1-i))=riseOf (r.read i (j+1)) := by
    have t := section_rise r s.order s.last
    rw [section_lets] at t
    rw [t,w,show riseOf 2=1 from rfl,(s.levels c).1,(s.levels c).2]
    unfold base
    cases f : r.dir i <;> cases h : r.dir j <;> simp [f,h] at u ⊢
  exact s.use_clip d c v (fun _ => by omega) ih

#print axioms BandWindow.use_clip
#print axioms BandWindow.nest
end Morgan.Bank.Road
