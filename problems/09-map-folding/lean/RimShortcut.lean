import CutTree

/-! The extreme steps of an entire subtree may be joined when
they are both leaves. Every potential blocker below the chosen
step disappears in the same deletion. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q h x y : Nat}

theorem Branch.rim (b : r.Branch p) : ∃ i j, r.Rim p i j := by
  obtain ⟨x,v,e⟩ := pick_first (r.touch p) ⟨p,.inl rfl⟩
  obtain ⟨y,f,w,a⟩ := last_before (r.touch p) (n:=r.len) ⟨p,b.within,.inl rfl⟩
  exact ⟨x,y,v,w,f,e,fun k l u h => Nat.not_le_of_gt l (a k u h)⟩

theorem Rim.clips (v : r.Rim p i j) (c : r.Core)
    (b : r.Branch p) (l : i<j) (s : r.Tip i) (t : r.Tip j) : r.Clip i (j+1) := by
  have u := v.bound
  have m := v.first.resolve_left (by rintro rfl;exact s.none _ u (v.last.resolve_left (by omega)))
  have n := v.last.resolve_left (by rintro rfl; exact t.none _ s.within m)
  have h1 := m.1.symm.trans n.1
  have w := c.good.onSame (Nat.le_of_lt s.within) (Nat.le_of_lt u) h1
  refine ⟨by omega,u,by omega,by rw [c.good.flip u,w],
    s.bridge t c b.within b.pulse m n (by omega),?_⟩
  intro k o a z v1 v2
  have f : ¬r.touch p k := by
    rcases z with h|h
    · exact v.left _ h
    exact v.right _ h o
  have e : r.clearOf k p := ⟨fun e => f (.inl e.symm),fun e => f (.inr e)⟩
  have r1 := c.good.faceTogether (a:=v2) (b:=v1) b.within s.within o b.pulse
    (m.1.trans a.symm) e v.first
  have r2 := c.good.faceTogether (a:=v2) (b:=v1) b.within t.within o b.pulse
    (m.1.trans a.symm) e v.last
  have := s.within
  apply swap (r1.1.symm.trans r2.2) <;> apply c.good.ne <;>
    first | omega | exact .inl (by omega)

theorem Residual.rim_blocked (d : r.Residual) (v : r.Rim p i j) (b : r.Branch p)
    (s : r.Tip i) (t : r.Tip j) (l : 0<i) (w : i<j) (u : j+1<r.len) :
    (¬(r.ClearCentral i ∧ r.ClearCentral (j+1))) ∧
    (¬(r.ClearCentral (i+1) ∧ r.ClearCentral j)) := by
  have c := d.toCore
  have e := v.clips c b w s t
  constructor
  · rintro ⟨f,g⟩
    have z : r.Cancelled i j := by
      intro k m n a
      rw [balanced_iff,balanced_iff]
      exact ⟨f.interval c (by omega) s t k m n a,g.interval c (by omega) s t k m n a⟩
    exact d.missing (z.shorten e c l u s t d.shorter)
  rintro ⟨f,g⟩
  have z : r.InsideZero i j := by
    intro k m n a
    exact ⟨f.interval c (by omega) s t k (by omega) (by omega) a,
      g.interval c (by omega) s t k (by omega) (by omega) a⟩
  exact d.missing (z.shorten e c l u s t d.shorter)

#print axioms Rim.clips
#print axioms Residual.rim_blocked

end Morgan.Bank.Road
