import EnclosingStep

/-! At a positive incident step the lower value transfers to the inside of its immediate parent. At a negative step use the upper value. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l : List Nat} {x y p : Nat}

def FlatUpper (r : Road) (l : List Nat) (x : Nat) :=
  ∀ i, i∈l → ∀ j, j∈l → r.wind x i = r.wind x j

def AllSteps (r : Road) (l : List Nat) :=
  ∀ k, r.Branch k → k ∈ l

theorem external.lower (h : r.external x) (s : ∀ k, k∈l → r.Branch k) :
    r.FlatLower l x := by
  intro i a j b
  have u := (s i a).within
  have v := (s j b).within
  rcases h with rfl|rfl
  · simp [lowerAt,wind_zero]
  simp [lowerAt,wind_end u,wind_end v,u,v]

theorem external.upper (h : r.external x) (s : ∀ k, k∈l → r.Branch k) :
    r.FlatUpper l x := by
  intro i a j b
  have u := s i a
  have v := s j b
  rw [h.at_zero i u.within u.pulse,h.at_zero j v.within v.pulse,wind_zero,wind_zero]

theorem FlatUpper.outside (h : r.FlatUpper l x) (c : r.Core)
    (f : r.AllSteps l) (u : x≤r.len) : r.external x := by
  obtain ⟨j,d,z,b⟩ := c.good.still c.ends.1 c.first
  apply c.on_edge u
  intro i a e
  rw [h i (f i ⟨a,e⟩) j (f j ⟨d,z⟩),b x u,wind_zero]

theorem Door.carry_out (t : r.Door p i y x) (c : r.Core)
    (s : ∀ k, k∈l → r.Branch k)
    (h : if r.dir i then r.FlatLower l x else r.FlatUpper l x) :
    if r.dir p then r.FlatUpper l y else r.FlatLower l y := by
  have v := t.foot.constant (c.good.child t.upper t.lower t.mark t.next.1.2)
  have w := t.start.constant t.mark
  have z (k) (m : k∈l) :
      2*((if r.dir i then r.lowerAt x k else r.wind x k) + r.outerTrace x k) =
      r.indexAt x - 2*r.lid x := by
    have a := s k m
    have b := c.index_eq a.within a.pulse (t.foot.bound t.lower)
    unfold traceAt lid at b
    unfold lowerAt outerTrace lid
    rw [v] at b ⊢
    cases q : r.dir i <;> simp [q] at b ⊢ <;>
      (try split at b) <;> (try split) <;> (try split) <;> omega
  have z1 (k) (m : k∈l) :
      2*((if r.dir p then r.wind y k else r.lowerAt y k) + r.innerTrace y k) =
      r.indexAt y - 2*r.base y := by
    have a := s k m
    have b := c.index_eq a.within a.pulse (t.start.bound t.upper)
    unfold traceAt lid at b
    unfold lowerAt innerTrace outerTrace shade base
    rw [w] at b ⊢
    cases q : r.dir p <;> simp [q] at b ⊢ <;>
      (try split at b) <;> (try split) <;> (try split) <;> omega
  have m (j) (a : j∈l) (k) (b : k∈l) :
      (if r.dir p then r.wind y j else r.lowerAt y j) =
      (if r.dir p then r.wind y k else r.lowerAt y k) := by
    have g := z j a
    have f := z k b
    have u := z1 j a
    have v1 := z1 k b
    have e := t.equal c.good (s j a).within (s j a).pulse
    have d := t.equal c.good (s k b).within (s k b).pulse
    have a1 : (if r.dir i then r.lowerAt x j else r.wind x j) =
        (if r.dir i then r.lowerAt x k else r.wind x k) := by
      split at h <;> rename_i g1 <;> simp only [g1,if_true,if_false] <;> exact h j a k b
    omega
  split <;> rename_i g1 <;> simp only [g1,if_true,if_false] at m <;> exact m

theorem Incident.of_arm (e : i∈l) (a : limb i x) (h : r.FlatLower l x) :
    r.Incident l i :=
  ⟨e,by rcases a with rfl|rfl; exact .inl h; exact .inr h⟩

theorem Encloser.direct (t : r.Encloser l p i) (g : r.Good)
    (s : ∀ k, k∈l → r.Branch k) (f : r.AllSteps l) : r.Direct p i := by
  refine ⟨t.2.1,?_⟩
  intro k u a
  have e := s p t.1
  exact t.2.2 k (f k ⟨u,g.child e.within u e.pulse a.2⟩) a

theorem Encloser.carry (t : r.Encloser l p i) (c : r.Core)
    (s : ∀ k, k∈l → r.Branch k) (f : r.AllSteps l)
    (e : i∈l) (a : limb i x)
    (h : if r.dir i then r.FlatLower l x else r.FlatUpper l x) :
    r.Incident l p := by
  obtain ⟨y,u,v⟩ := t.2.1.covered a
  have b := s p t.1
  have d : r.Door p i y x :=
    ⟨b.within,(s i e).within,b.pulse,t.direct c.good s f,u,a,v⟩
  apply Incident.of_arm t.1 u
  have w := d.carry_out c s h
  split at w
  · exact (w.outside c f (u.bound b.within)).lower s
  exact w

#print axioms Encloser.carry

end Morgan.Bank.Road
