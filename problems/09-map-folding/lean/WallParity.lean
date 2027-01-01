import Visits
import InsideSum

/-! Count the lower walls of one visit along a row of another.
Only nonalternation and the definition of a band enter this argument. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}


def trace (w : Order) (s : Bool) (i j z : Nat) :=
  between i j (fun k => flag (w k s < z))

def belowGate (B : SetN) (w : Order) (s t : Bool) (i k : Nat) :=
  onPage (k%2) i (flag (w (home B i) s < w (home B k) t))

theorem insideBit (a : x≠z) (b : y≠z) :
    (flag (z<x) ^^ flag (z<y)) = flag (mid x y z) := by
  rw [xorbool,eqflag]
  unfold mid;omega

theorem Visit.along (v : Visit n B i j) (h : Legal n w) (b : Band n w B)
    (e : Edge n p x y) (l : B x) (r : B y) (d : edge x y<i ∨ j<edge x y)
    (s t : Bool) : trace w s i j (w x t) = trace w s i j (w y t) := by
  have u := v.top
  have c : p<2 := by rw [e.page];omega
  let f := fun k => flag (w k s < w x t) ^^ flag (w k s < w y t)
  have q (k : Nat) (a : i≤k) (z : k≤j) (m : k%2=p) : f k=f (k+1) := by
    have g := forward (show k<n by omega)
    rw [m] at g
    have w1 : edge x y≠edge k (k+1) := by
      rw [show edge k (k+1)=k by unfold edge;omega];omega
    obtain ⟨a1,b1,c1,d1⟩ := e.distinct g w1
    have w2 := h.parallel (s:=t) (t:=s) e g (.inl w1)
    unfold f
    rw [insideBit (h.ne e.left g.left (.inl a1)) (h.ne e.right g.left (.inl c1)),
      insideBit (h.ne e.left g.right (.inl b1)) (h.ne e.right g.right (.inl d1)),eqflag]
    exact w2
  have outside (k : Nat) (a : k≤n) (z : ¬B k) : f k=false := by
    unfold f
    rw [insideBit (h.ne e.left a (.inl fun m => z (m ▸ l)))
      (h.ne e.right a (.inl fun m => z (m ▸ r))),Ribbon.no]
    exact b.outside e.left e.right a l r z t t s
  have w1 : onPage p i (f (i+1))=false := by
    unfold onPage
    split
    next d => exact (q i (by omega) (Nat.le_of_lt v.lt) d).symm.trans (outside i (Nat.le_of_lt v.left.lt) v.first)
    rfl
  have w2 : onPage p j (f j)=false := by
    unfold onPage
    split
    next d => exact (q j (Nat.le_of_lt v.lt) (by omega) d).trans (outside _ v.top v.last)
    rfl
  rw [← eqbit]
  unfold trace
  rw [← between.add]
  change between i j f=false
  rw [between.reduce v.lt c (fun k a l => q k (by omega) (by omega)),w1,w2];rfl

theorem Visit.gates (v : Visit n B i j) (h : Legal n w) (b : Band n w B)
    (g : Gate n B k) (s t : Bool) :
    trace w s i j (w (home B k) t) =
      (belowGate B w s t i k ^^ belowGate B w s t j k) := by
  have l := v.top
  have e := g.edge
  let f := fun a => flag (w a s < w (home B k) t)
  have q (a : Nat) (u : i<a) (z : a<j) (p : a%2=k%2) : f a=f (a+1) := by
    have d := forward (show a<n by omega)
    rw [p] at d
    have ne : edge a (a+1) ≠ edge (home B k) (away B k) := by
      rw [g.idx,show edge a (a+1)=a by unfold edge;omega]
      exact fun c => v.full u z (c.symm ▸ g)
    obtain ⟨a1,_,a2,_⟩ := d.distinct e ne
    have r := h.parallel (s:=s) (t:=t) d e (.inl ne)
    unfold free at r
    have out := b.outside d.left d.right e.right (v.inner _ u (by omega))
      (v.inner _ (by omega) z) g.out s s t
    have r0 := mt r.mp out
    rw [mid.cut (h.ne d.left e.left (.inl a1)) (h.ne d.right e.left (.inl a2))] at r0
    exact eqflag.mpr (not_not.mp r0)
  unfold belowGate
  rw [v.start,v.finish]
  exact between.reduce v.lt (by omega) q

theorem Visit.parity (v : Visit n B i j) (q : Visit n B k l)
    (h : Legal n w) (b : Band n w B) (d : i≠k) (s t : Bool) :
    (belowGate B w s t i k ^^ belowGate B w s t j k) =
    (belowGate B w s t i l ^^ belowGate B w s t j l) := by
  rw [← v.gates h b q.left,← v.gates h b q.right,q.start,q.finish]
  have o := v.apart q d
  have t1 := q.top
  apply between.same q.lt (fun z => trace w s i j (w z t))
  intro a m p
  exact v.along h b (forward (by omega)) (q.inner _ m (by omega))
    (q.inner _ (by omega) p) (by unfold edge;omega) s t

#print axioms Visit.parity

end

end Ribbon
