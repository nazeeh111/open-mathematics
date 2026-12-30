import ReturnCuts

/-! Represent a cyclically ordered selection by its surviving straight steps and a cut where the lower value is constant. Splitting at a return preserves these requirements. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w : List Nat} {x y p : Nat}

def retained (l : List Nat) : Nat → Prop := fun k => k ∈ l

def afterCut (x i j : Nat) : Prop :=
  (x ≤ i ∧ (i < j ∨ j < x)) ∨ (i < j ∧ j < x)

def lowerAt (r : Road) (x i : Nat) : Int :=
  r.wind x i - if i<x then 1 else 0

def FlatLower (r : Road) (l : List Nat) (x : Nat) :=
  ∀ i, i∈l → ∀ j, j∈l → r.lowerAt x i = r.lowerAt x j

structure Tour (r : Road) (x : Nat) (l : List Nat) : Prop where
  steps : ∀ i, i∈l → r.Branch i
  order : l.Pairwise (afterCut x)
  path : r.Follows (retained l) x l x
  cancels : r.Retrace (retained l) l
  start : r.FlatLower l x

theorem Core.tour (c : r.Core) : r.Tour 0 (r.pulseList 0 r.len) := by
  have v (k : Nat) (h : k ∈ r.pulseList 0 r.len) : r.Branch k := by
    simp [pulseList,List.mem_range'] at h
    exact ⟨h.1,h.2⟩
  have e := c.follows_all (Nat.zero_le r.len) (Nat.le_refl _)
  have u := e.ends c.retraces
  refine ⟨v,?_,(e.right u.symm).restrict v,c.retraces.restrict v,?_⟩
  · have d : (r.pulseList 0 r.len).Pairwise (· < ·) := by
      unfold pulseList
      exact List.Pairwise.filter _ (List.pairwise_lt_range' 1)
    exact d.imp (fun h => .inl ⟨Nat.zero_le _,.inl h⟩)
  intro i _ j _
  simp [lowerAt,wind_zero]

theorem FlatLower.subset (z : r.FlatLower l x) (h : ∀ i, i∈v → i∈l) :
    r.FlatLower v x := fun i a j b => z i (h i a) j (h j b)

theorem Tour.cut (d : r.Tour x (v++w)) (f : r.Retrace (retained (v++w)) v)
    (g : r.Retrace (retained (v++w)) w) :
    r.Tour x v ∧ r.Tour x w := by
  have a (i : Nat) (z : i∈v) : i∈v++w := List.mem_append.mpr (.inl z)
  have b (i : Nat) (z : i∈w) : i∈v++w := List.mem_append.mpr (.inr z)
  obtain ⟨y,h,k⟩ := d.path.split
  have t := h.ends f
  obtain ⟨u,q,_⟩ := List.pairwise_append.mp d.order
  exact ⟨⟨fun i z => d.steps i (a i z),u,(h.right t.symm).restrict a,
    f.restrict a,d.start.subset a⟩,⟨fun i z => d.steps i (b i z),q,(k.left t).restrict b,
    g.restrict b,d.start.subset b⟩⟩

/-- Each primitive piece either consists of a single stationary step, or
its two boundary movements are inverse on every retained coordinate. -/
theorem Tour.singleton (d : r.Tour x [i]) (c : r.Core) : r.dir i=false := by
  have s := d.steps i (by simp)
  have f := d.cancels.total (k:=i) (by simp [retained])
  have u := c.active.enter s.within s.pulse
  have v := c.active.leave s.within s.pulse
  cases z : r.dir i
  · rfl
  simp [increment] at f
  simp [base,z] at u v
  omega

theorem Tour.boundary (d : r.Tour x (i :: v ++ [j])) :
    r.Branch i ∧ r.Branch j ∧ afterCut x i j ∧
    r.Agrees (retained (i :: v ++ [j])) i (j+1) := by
  have o := (List.pairwise_append.mp d.order).2.2 i (by simp) j (by simp)
  obtain ⟨z,a,b⟩ := d.path.split
  have e : r.Agrees (retained (i :: v ++ [j])) (j+1) x := b.2
  exact ⟨d.steps i (by simp), d.steps j (by simp), o,a.1.symm.trans e.symm⟩

theorem Tour.rise (d : r.Tour x (i :: v ++ [j])) (c : r.Core)
    (h : r.dir i ≠ r.dir j) :
    (i < j ∧ r.level j = r.level i + 1) ∨ (j < i ∧ r.level i = r.level j + 1) := by
  obtain ⟨a,b,o,t⟩ := d.boundary
  have m := c.active.enter a.within a.pulse
  have n := c.active.leave b.within b.pulse
  have p := d.start i (by simp) j (by simp)
  have l := t j (by simp [retained])
  have e := d.path.1 i (by simp [retained])
  have f := d.path.1 j (by simp [retained])
  have z : r.base i+r.base j=1 := by
    unfold base
    cases l1 : r.dir i <;> cases l2 : r.dir j <;> simp [l1,l2] at h ⊢
  unfold lowerAt at p
  unfold afterCut at o
  split at p <;> split at p <;> omega

#print axioms Core.tour
#print axioms Tour.cut
#print axioms Tour.rise
end Morgan.Bank.Road
