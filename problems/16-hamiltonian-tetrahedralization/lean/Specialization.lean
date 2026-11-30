import Std

namespace Specialization

variable {V : Type}

/-- A finite ordering lists each vertex exactly once. -/
def ListsAll {m : Nat} (order : Fin m → V) : Prop :=
  (∀ i j, order i = order j → i = j) ∧ (∀ v, ∃ i, order i = v)

def CyclicNext {m : Nat} (i j : Fin m) : Prop :=
  i.val + 1 = j.val ∨ (i.val + 1 = m ∧ j.val = 0)

def CycleOrder {m : Nat} (E : V → V → Prop) (order : Fin m → V) : Prop :=
  ListsAll order ∧ ∀ i j, CyclicNext i j → E (order i) (order j)

def WalkOrder {m : Nat} (E : V → V → Prop) (order : Fin m → V) : Prop :=
  ∀ i j, i.val + 1 = j.val → E (order i) (order j)

/-- Addition of the cut position, with a single wrap around the index circle. -/
private def rotate {n : Nat} (cut i : Fin (n+1)) : Fin (n+1) :=
  ⟨if cut.val + i.val < n+1 then cut.val + i.val else cut.val + i.val - (n+1), by
    have := cut.isLt
    have := i.isLt
    split <;> omega⟩

private theorem rotate_inj {n : Nat} (cut i j : Fin (n+1))
    (h : rotate cut i = rotate cut j) : i = j := by
  have e := congrArg Fin.val h
  have := cut.isLt
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  simp only [rotate] at e
  repeat' split at e
  all_goals omega

private theorem rotate_onto {n : Nat} (cut j : Fin (n+1)) :
    ∃ i, rotate cut i = j := by
  have := cut.isLt
  have := j.isLt
  by_cases h : cut.val ≤ j.val
  · refine ⟨⟨j.val - cut.val, by omega⟩, Fin.ext ?_⟩
    simp only [rotate]
    split <;> omega
  · refine ⟨⟨n+1+j.val-cut.val, by omega⟩, Fin.ext ?_⟩
    simp only [rotate]
    split <;> omega

private theorem rotate_step {n : Nat} (cut i j : Fin (n+1))
    (h : i.val+1 = j.val) : CyclicNext (rotate cut i) (rotate cut j) := by
  have := cut.isLt
  have := i.isLt
  have := j.isLt
  simp only [CyclicNext, rotate]
  repeat' split
  all_goals omega

/-- Cut the cycle immediately before any prescribed vertex. This also supplies
    the old part of a path when a new cap vertex can precede that vertex. -/
theorem open_at {n : Nat} {E : V → V → Prop} {order : Fin (n+1) → V}
    (cycle : CycleOrder E order) (x : V) :
    ∃ q : Fin (n+1) → V, ListsAll q ∧ q 0 = x ∧ WalkOrder E q := by
  obtain ⟨⟨inj, onto⟩, edges⟩ := cycle
  obtain ⟨cut, hcut⟩ := onto x
  refine ⟨fun i => order (rotate cut i), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun i j e => rotate_inj cut i j (inj _ _ e)
  · intro v
    obtain ⟨j,hj⟩ := onto v
    obtain ⟨i,hi⟩ := rotate_onto cut j
    exact ⟨i, by simpa [hi] using hj⟩
  · have hz : rotate cut 0 = cut := by
      apply Fin.ext
      simp [rotate, cut.isLt]
    simpa [hz] using hcut
  · exact fun i j h => edges _ _ (rotate_step cut i j h)

/-- Deleting a single vertex from a spanning cycle leaves a spanning path
    in the survivor graph whenever its surviving adjacencies are retained.
    The conclusion specifies exactly the image and injectivity of the new
    order, including when the removed vertex was the sole vertex. -/
theorem delete_one {n : Nat} {E E' : V → V → Prop} {order : Fin (n+1) → V}
    (cycle : CycleOrder E order) (x : V)
    (retain : ∀ a b, a ≠ x → b ≠ x → E a b → E' a b) :
    ∃ p : Fin n → V, (∀ i j, p i = p j → i = j) ∧
      (∀ v, (∃ i, p i = v) ↔ v ≠ x) ∧ WalkOrder E' p := by
  obtain ⟨q, ⟨inj, onto⟩, hx, steps⟩ := open_at cycle x
  have avoids (i : Fin n) : q i.succ ≠ x := by
    intro e
    have eq := inj _ _ (e.trans hx.symm)
    have := congrArg Fin.val eq
    simp at this
  refine ⟨fun i => q i.succ, ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.succ_inj.mp (inj _ _ h)
  · intro v
    constructor
    · rintro ⟨i,rfl⟩
      exact avoids i
    · intro hv
      obtain ⟨i,hi⟩ := onto v
      refine Fin.cases ?_ (fun j => ?_) i hi
      · intro h0
        exact False.elim (hv (h0.symm.trans hx))
      · exact fun hj => ⟨j,hj⟩
  · exact fun i j h => retain _ _ (avoids _) (avoids _)
      (steps i.succ j.succ (by simpa using congrArg Nat.succ h))

/-- Prepend one new cap vertex to a cycle opened at its chosen contact.
    The graph on Option V represents the new vertex by none. -/
theorem attach_one {n : Nat} {E : V → V → Prop} {F : Option V → Option V → Prop}
    {order : Fin (n+1) → V} (cycle : CycleOrder E order) (x : V)
    (contact : F none (some x)) (retain : ∀ a b, E a b → F (some a) (some b)) :
    ∃ p : Fin (n+2) → Option V, ListsAll p ∧ p 0 = none ∧ WalkOrder F p := by
  obtain ⟨q, ⟨inj, onto⟩, hx, steps⟩ := open_at cycle x
  let p : Fin (n+2) → Option V := Fin.cases none (fun i => some (q i))
  refine ⟨p, ⟨?_, ?_⟩, rfl, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      exact Fin.cases (fun _ => rfl) (fun b h => by simp [p] at h) j
    · intro j
      refine Fin.cases (fun h => by simp [p] at h) (fun b h => ?_) j
      have e : q a = q b := Option.some.inj h
      exact congrArg Fin.succ (inj _ _ e)
  · intro v
    cases v with
    | none => exact ⟨0, rfl⟩
    | some w =>
      obtain ⟨j,hj⟩ := onto w
      exact ⟨j.succ, congrArg some hj⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      refine Fin.cases (fun h => by simp at h) (fun b h => ?_) j
      have hb : b = 0 := Fin.ext (by simpa using h.symm)
      subst b
      change F none (some (q 0))
      simpa [hx] using contact
    · intro j
      refine Fin.cases (fun h => by simp at h) (fun b h => ?_) j
      have e : (a.val+1)+1 = b.val+1 := h
      exact retain _ _ (steps a b (by omega))

end Specialization

#print axioms Specialization.open_at
#print axioms Specialization.delete_one
#print axioms Specialization.attach_one
