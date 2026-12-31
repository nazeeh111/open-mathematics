import ChainArms

/-! Geometric fork-freeness depends only on wall positions.
Reverse a prefix or remove a prefix to obtain the two arms. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


def linearOrder (r : Road) : Prop :=
  ∀ p i j, p<r.len → (r.Below p (p+1) ∨ r.Below (p+1) p) →
  i<r.len → j<r.len → r.transit p i → r.transit p j →
    i=j ∨ r.transit i j ∨ r.transit j i

theorem Good.linear_iff (g : r.Good) : r.LinearRays ↔ r.linearOrder := by
  constructor
  · intro f p i j l a
    exact f p i j ⟨l,(g.separated l).mpr a⟩
  intro f p i j h
  exact f p i j h.within ((g.separated h.within).mp h.pulse)

theorem linearOrder.tail (f : r.linearOrder) (k : Nat) : (r.rest k).linearOrder := by
  intro p i j t h l m a b
  change p<r.len-k at t
  change i<r.len-k at l
  change j<r.len-k at m
  rw [transit_rest] at a b
  rw [transit_rest,transit_rest]
  exact (f _ _ _ (by omega) h (by omega) (by omega) a b).imp_left (by omega)

theorem linearOrder.back (f : r.linearOrder) (k : Nat) : (r.retreat k).linearOrder := by
  intro p i j t h l m a b
  change p<r.len-k at t
  change i<r.len-k at l
  change j<r.len-k at m
  have q : r.Below (r.bar p) (r.bar p+1) ∨ r.Below (r.bar p+1) (r.bar p) := by
    rw [bar,show r.len-(p+1)+1=r.len-p by omega]
    exact h.symm
  rw [transit_retreat r k t l] at a
  rw [transit_retreat r k t m] at b
  rw [transit_retreat r k l m,transit_retreat r k m l]
  exact (f _ _ _ (by unfold bar; omega) q (by unfold bar; omega)
    (by unfold bar; omega) a b).imp_left (by unfold bar; omega)
end Morgan.Bank.Road

namespace Morgan.Bank
open Comb Sweep ThreeRows.Rectangles Arches DiskWords

def ranks (n : Nat) (w : Layers) : Road :=
  ⟨n-1, fun i a => w ⟨row a,i⟩, fun _ => false⟩

def Normal (m : Sheet) := ∃ w, Valid m w ∧ (ranks m.width w).linearOrder

variable {m : Sheet} {w : Layers} {v : Strip}

theorem splitLinear (a : Agrees m v) (t : Valid m w) (h : (ranks m.width w).linearOrder) :
    ∃ k, k < v.n ∧ Arm (segment (right v k)) ∧ Arm (segment (left v k)) := by
  obtain ⟨k,b,g⟩ := minimum (bottomRank w) a.nonempty
  have hk : k < m.width := by rw [a.cols]; exact b
  have q := forwards hk
  rw [a.cols] at q h
  let x : Rooted (right v k) := ⟨_,_,agreeRight a b,q.preserve t,right_neg _ _,
    fun i hi => g (k+i) (by change i<v.n-k at hi;omega)⟩
  let y : Rooted (left v k) := ⟨_,_,agreeLeft a b,(backwards hk).preserve t,left_neg _ _,
    fun i _ => g (k-i) (by omega)⟩
  refine ⟨k,b,x.from_linear (x.good.linear_iff.mpr ?_),y.from_linear (y.good.linear_iff.mpr ?_)⟩
  · have e := h.tail k
    have u : ((ranks v.n w).rest k).len=x.road.len := by
      change v.n-1-k=v.n-k-1
      omega
    unfold Road.linearOrder at e
    rw [u] at e
    exact e
  have d : (ranks (k+1) (w ∘ lift (fun i => k-i))).linearOrder := by
    have t' : ((ranks v.n w).front k).linearOrder :=
      fun p i j l s m z => h p i j (Nat.lt_of_lt_of_le l (show k ≤ (ranks v.n w).len by
        change k≤v.n-1;omega)) s (by change i<k at m;change i<v.n-1;omega)
          (by change j<k at z;change j<v.n-1;omega)
    exact t'.back 0
  exact d

end Morgan.Bank

namespace Morgan.Packed
open Bank ThreeRows.Rectangles ThreeRows.Bounded.Bits

def Normalization := ∀ m : Sheet, m.height=2 → 0<m.width → Foldable m → Bank.Normal m

theorem complete_of_normal (op : Normalization) (w : Word) (h : atHeight 2 w) :
    Boundary.marked w := by
  obtain ⟨n,l,f⟩ := (at_two w).mp h
  have ok := local_checks (w:=w) l f
  have a := agreement (w:=w) n l ok
  apply recognize l ok
  obtain ⟨r,t,z⟩ := op _ a.rows (by rw [a.cols];exact a.nonempty) f
  obtain ⟨k,b,p,q⟩ := Bank.splitLinear a t z
  exact together b p q

#print axioms complete_of_normal
end Morgan.Packed
