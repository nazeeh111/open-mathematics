import RayChain
import EnclosingStep

/-! A cancellation on all coordinates chooses immediate neighbors
in the ray forest at each mixed pair. Hence its matching already has
the original charges. No restriction of the coordinates is needed. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v : List Nat}

theorem Inverse.direct (c : r.Core) (e : r.Inverse r.Branch i j)
    (a : r.Branch i) (_b : r.Branch j) (d : r.dir i=true) (n : i≠j) :
    r.Direct i j := by
  have u := (c.active.opposite_changes a.within a.pulse d n (e i a)).1
  refine ⟨u,?_⟩
  intro k l t y
  have m : r.Branch k := ⟨l,c.good.child a.within l a.pulse t.2⟩
  have v := free_increment c.active a (fun w : r.transit k i => no_self _ _ (t.trans w))
  rw [if_neg (fun z => t.diff z.1.symm), e _ m] at v
  have g := c.active.value_below l m.pulse y
  have eq : r.wind (j+1) k = r.wind j k := by unfold increment at v;omega
  apply nonzero_weight r j
  unfold signedCut at g
  rw [eq] at g
  omega

theorem LinearRays.inverse (f : r.LinearRays) (c : r.Core)
    (e : r.Inverse r.Branch i j) (a : r.Branch i) (b : r.Branch j) (l : i<j) :
    r.OrderedEnds i j := by
  rw [OrderedEnds,Nat.min_eq_left (Nat.le_of_lt l),Nat.max_eq_right (Nat.le_of_lt l)]
  by_cases z : r.dir i=true
  · obtain ⟨k,t⟩ := f.child c a z
    have h := t.path j b.within (e.direct c a b z (by omega))
    subst k
    exact Simple.usable (.inl t) c l
  by_cases z' : r.dir j=true
  · obtain ⟨k,t⟩ := f.child c b z'
    have h := t.path i a.within (e.symm.direct c b a z' (by omega))
    subst k
    exact Simple.usable (.inr t) c l
  exact .inl ⟨Bool.eq_false_iff.mpr z,Bool.eq_false_iff.mpr z'⟩

theorem LinearRays.selection (f : r.LinearRays) (c : r.Core)
    (h : r.Retrace r.Branch v) (m : ∀ k∈v, r.Branch k)
    (o : v.Pairwise (· < ·)) : r.Selection v := by
  induction h with
  | nil => exact .nil
  | @still i q =>
    have a := m i (by simp)
    have g := free_increment c.active a (no_self r i)
    rw [q i a] at g
    exact .still (Bool.eq_false_iff.mpr fun b => by simp [b] at g)
  | @enclose i j v e _ ih =>
    have z := List.pairwise_append.mp o
    have l := z.2.2 i (by simp) j (by simp)
    exact .enclose (f.inverse c e (m i (by simp)) (m j (by simp)) l)
      (ih (fun k t => m k (by simp [t])) (List.pairwise_cons.mp z.1).2)
  | join _ _ ih jh =>
    have z := List.pairwise_append.mp o
    exact .join (ih (fun k t => m k (by simp [t])) z.1)
      (jh (fun k t => m k (by simp [t])) z.2.1)

theorem LinearRays.core (f : r.LinearRays) (c : r.Core) : r.Paper := by
  have d := f.selection c c.retraces c.tour.steps
    (by unfold pulseList;exact List.Pairwise.filter _ (List.pairwise_lt_range' 1))
  apply c.of_support
  simpa only [SegmentSupport,level,letters,show turn []=0 from rfl,
    Int.add_zero,Nat.sub_zero,word] using d.segment (Nat.zero_le r.len) rfl

#print axioms LinearRays.core
end Morgan.Bank.Road
