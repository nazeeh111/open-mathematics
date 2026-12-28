import LeafSector
import SealedShortcut

/-! Two leaf steps through a given straight step have four mutually
disjoint intervals across the two steps. Every retained hinge on
that page gives the same test result at all walls of each leaf. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y m : Nat}

theorem Tip.test (t : r.Tip i) (g : r.Good) (u : k<r.len)
    (e : i%2=k%2) (d : k≠i) (w : limb i x) (a b : Bool) :
    Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall x b) := by
  have z := g.openBand (a:=a) t.within u t.pulse e ⟨d,t.none k u⟩
  rcases w with rfl|rfl
  · exact z.first _
  exact z _ _

theorem Tip.excludes (t : r.Tip i) (g : r.Good) (l : p<r.len) (f : r.straight p)
    (u : j<r.len) (m : r.transit p i) (n : r.transit p j) (d : i≠j)
    (w : limb i x) (z : limb j y) : ¬r.contains x y := by
  intro h
  obtain ⟨v,b,c⟩ := m.covered w
  have e := g.uniform t.within u t.pulse (m.1.symm.trans n.1)
    ⟨Ne.symm d,t.none j u⟩ w
  apply g.two_limbs l u f n b
  rcases z with rfl|rfl
  · exact ⟨c.trans h,c.trans (e.mp h)⟩
  exact ⟨c.trans (e.mpr h),c.trans h⟩

theorem Good.separate_columns (g : r.Good) (l : x≤r.len) (u : y≤r.len)
    (d : x≠y) (a : ¬r.contains x y) (b : ¬r.contains y x) :
    r.Below x y ∨ r.Below y x := by
  have h := g.seam l u d
  have v := g.ne (a:=false) (b:=false) l u (.inl d)
  have v1 := g.ne (a:=true) (b:=false) l u (.inl d)
  have v2 := g.ne (a:=false) (b:=true) l u (.inl d)
  have v3 := g.ne (a:=true) (b:=true) l u (.inl d)
  have w := g.order l
  have z := g.order u
  unfold Apart inside at h
  unfold contains lo hi at a b
  unfold lo hi at w z
  unfold Below lo hi
  omega

theorem Good.disjoint_bridge (g : r.Good) (l : x≤r.len) (u : y≤r.len)
    (t : r.Below x y ∨ r.Below y x)
    (v : r.dir x=r.dir y) (d : r.side y= !r.side x) :
    r.bridge x y := by
  have h := g.ne (a:=false) (b:=true) l l (.inr (by decide))
  have f := g.ne (a:=false) (b:=true) u u (.inr (by decide))
  have p : r.face y= !r.face x := by
    unfold side at d
    rw [v] at d
    revert d
    cases r.dir y <;> cases r.face x <;> cases r.face y <;> decide
  have t1 : r.wall y true < r.wall y false ↔ ¬ r.wall x true < r.wall x false := by
    by_cases c : r.wall x true < r.wall x false <;> simp [face,c] at p ⊢ <;> assumption
  unfold Below lo hi at t
  unfold bridge Apart inside
  omega

theorem Tip.bridge (t : r.Tip i) (v : r.Tip j) (c : r.Core)
    (l : p<r.len) (f : r.straight p) (m : r.transit p i) (n : r.transit p j)
    (d : i≠j) : r.bridge i (j+1) := by
  have b := c.good
  have h := t.within
  have u := v.within
  have h1 := m.1.symm.trans n.1
  apply b.disjoint_bridge (Nat.le_of_lt h) u
  · exact b.separate_columns (by omega) u (by omega)
      (t.excludes b l f u m n d (.inl rfl) (.inr rfl))
      (v.excludes b l f h n m (Ne.symm d) (.inr rfl) (.inl rfl))
  · exact (t.ground c.active).1.trans ((v.ground c.active).1.symm.trans v.pulse)
  rw [b.flip u,b.onSame (Nat.le_of_lt h) (Nat.le_of_lt u) h1]

def freePair (r : Road) (i j : Nat) :=
  ∀ k, k<r.len → k%2=i%2 → k≠i → k≠j →
    ∀ a, Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall j false)

theorem Tip.clips (t : r.Tip i) (v : r.Tip j) (c : r.Core)
    (l : p<r.len) (f : r.straight p) (m : r.transit p i) (n : r.transit p j)
    (d : i<j) (q : r.freePair i j) : r.Clip i (j+1) := by
  have h1 := m.1.symm.trans n.1
  have u := v.within
  have w := c.good.onSame (Nat.le_of_lt t.within) (Nat.le_of_lt u) h1
  refine ⟨by omega,u,by omega,by rw [c.good.flip u,w],t.bridge v c l f m n (by omega),?_⟩
  intro k o b z a e
  have h := q k o b (by omega) (by omega) e
  have h2 := t.test c.good o b.symm (by omega) (.inl rfl) e a
  have h3 := v.test c.good o (by omega) (by omega) (.inr rfl) e a
  have := t.within
  apply swap (h2.symm.trans (h.trans h3)) <;> apply c.good.ne <;>
    first | omega | exact .inl (by omega)

#print axioms Tip.clips

end Morgan.Bank.Road
