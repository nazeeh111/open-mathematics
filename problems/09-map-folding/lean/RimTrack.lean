import VisitInterior

/-! A visit with two leaf ends gives a signed rank count which can
be transported along either exterior part of the order. The two
parts will be compared at the terminal columns. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y : Nat}

structure Rim (r : Road) (p x y : Nat) : Prop where
  first : r.touch p x
  last : r.touch p y
  bound : y<r.len
  left : ∀ k, k<x → ¬r.touch p k
  right : ∀ k, y<k → k<r.len → ¬r.touch p k

theorem Visit.off (v : r.Visit p i j) (t : r.Twig p) (g : r.Good)
    (l : k<r.len) (u : k<i ∨ j<k) (w : ¬r.touch p k) :
    r.track i j k=r.track i j (k+1) := by
  have b := v.lt
  have a := v.last
  suffices r.track i j k-r.track i j (k+1)=0 by omega
  rw [track_step,stretch_zero (p:=k) v.lt v.page]
  · split
    next q =>
      have z : r.clearOf k p := ⟨fun b => w (.inl b.symm),fun h => w (.inr h)⟩
      have y1 := g.faceTogether (a:=false) (b:=false) t.within
        (Nat.lt_trans b a) l t.pulse (v.firstHit.page.trans q) z v.firstHit
      have y2 := g.faceTogether (a:=false) (b:=false) t.within
        a l t.pulse (v.firstHit.page.trans q) z v.lastHit
      exact g.shift_outer (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (v.color g) (y1.2.symm.trans y2.1)
    rfl
  intro z a1 b1 q
  apply g.shift_pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact g.along (by omega) (by omega) q (.inl (by omega))

theorem Visit.travel (v : r.Visit p i j) (t : r.Twig p) (g : r.Good)
    (l : x≤y) (a : y≤r.len) (b : y≤i ∨ j<x)
    (w : ∀ k, x≤k → k<y → ¬r.touch p k) :
    r.track i j x=r.track i j y := by
  induction y with
  | zero =>
    rw [Nat.eq_zero_of_le_zero l]
  | succ y ih =>
    by_cases e : x=y+1
    · rw [e]
    exact (ih (by omega) (by omega) (by omega) (fun k h z => w k h (by omega))).trans
      (v.off t g (by omega) (by omega) (w y (by omega) (by omega)))

theorem Rim.planar (d : r.Rim p x y) (v : r.Visit p i j) (t : r.Twig p)
    (g : r.Good) (balance : r.track i j 0=r.track i j r.len)
    (l : x≤i) (u : j≤y) :
    Apart (r.wall (i+1) false) (r.wall j false)
      (r.wall x false) (r.wall (y+1) false) := by
  have a := v.lt
  have b := v.last
  have q := d.bound
  have z := v.travel t g (Nat.zero_le x) (by omega) (.inl l)
    (fun k _ h => d.left k h)
  have w := v.travel t g (x:=y+1) (y:=r.len) q (Nat.le_refl _) (.inr (by omega))
    (fun k h e => d.right k h e)
  have e : r.track i j x-r.track i j (y+1)=0 := by omega
  rw [track_step,stretch_zero (p:=i) v.lt v.page,if_pos rfl] at e
  · exact g.shift_return (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (v.color g) e
  intro k c a1 e
  apply g.shift_pair (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have g1 := v.face t g c a1 e.symm (by omega) d.first (.inl rfl)
  have g2 := v.face t g c a1 e.symm q d.last (.inr rfl)
  exact g1.symm.trans g2

#print axioms Rim.planar

end Morgan.Bank.Road
