import JointFormula

/-!
Eliminate every comparison except a top against a bottom cell.
The two prescribed orders are read on the rows where they are defined.
-/
namespace ThreeRows.Joint
open MapFolding

variable {n : Nat}
abbrev Matrix (n : Nat) := Fin n → Fin n → Bool

def Extends (r : Relation n) (u v : Table n) : Prop :=
  (∀ x y, x.1 ≠ 2 → y.1 ≠ 2 → (r x y ↔ u x y = true)) ∧
  (∀ x y, x.1 ≠ 0 → y.1 ≠ 0 → (r x y ↔ v x y = true))

def Agree (u v : Table n) : Prop :=
  ∀ x y, x.1 = 1 → y.1 = 1 → (u x y = true ↔ v x y = true)

def join (u v : Table n) (z : Matrix n) : Relation n := fun x y =>
  if x.1 = 0 ∧ y.1 = 2 then z x.2 y.2 = true
  else if x.1 = 2 ∧ y.1 = 0 then ¬ z y.2 x.2 = true
  else if x.1 ≠ 2 ∧ y.1 ≠ 2 then u x y = true else v x y = true

theorem known {u v : Table n} (h : Agree u v) (z : Matrix n) :
    Extends (join u v z) u v := by
  constructor
  · intro a b x y
    simp [join,x,y]
  · intro a b x y
    unfold join
    split
    · omega
    split
    · omega
    split
    · exact h _ _ (by omega) (by omega)
    · rfl

theorem unique (u v : Table n) (z w : Matrix n) (same : join u v z = join u v w) :
    z = w := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  have e := congrArg (fun r : Relation n => r (0,i) (2,j)) same
  exact Iff.of_eq e

theorem bijection (m : Assignment n) (u v : Table n) (r : Relation n) :
    (ValidStack m r ∧ Extends r u v) ↔
    Agree u v ∧ ∃ z : Matrix n, (∀ c ∈ clauses m, satisfied (join u v z) c) ∧
      r = join u v z ∧ ∀ w, r = join u v w → w = z := by
  constructor
  · rintro ⟨ok,a,b⟩
    constructor
    · intro x y hx hy
      exact (a x y (by omega) (by omega)).symm.trans (b x y (by omega) (by omega))
    classical
    let z : Matrix n := fun i j => decide (r (0,i) (2,j))
    have e : r = join u v z := by
      funext x y
      apply propext
      unfold join
      split
      · obtain ⟨hr,hs⟩ := ‹x.1 = 0 ∧ y.1 = 2›
        rcases x with ⟨p,i⟩
        rcases y with ⟨q,j⟩
        dsimp only at hr hs
        simp [z,hr,hs]
      split
      · obtain ⟨hr,hs⟩ := ‹x.1 = 2 ∧ y.1 = 0›
        have ne : x ≠ y := fun e => by subst y; omega
        have rev : r x y ↔ ¬r y x := by
          constructor
          · exact fun h k => ok.1 x (ok.2.1 h k)
          · exact fun k => (ok.2.2.1 x y ne).resolve_right k
        rw [rev]
        rcases x with ⟨p,i⟩
        rcases y with ⟨q,j⟩
        dsimp only at hr hs
        simp [z,hr,hs]
      split
      · exact a x y (by omega) (by omega)
      · exact b x y (by omega) (by omega)
    exact ⟨z,(correct m _).mpr (e ▸ ok),e,fun w h => unique u v w z (h.symm.trans e)⟩
  · rintro ⟨h,z,p,rfl,_⟩
    exact ⟨(correct m _).mp p,known h z⟩

theorem merge (m : Assignment n) (u v : Table n) :
    (∃ r, ValidStack m r ∧ Extends r u v) ↔
    Agree u v ∧ ∃ z : Matrix n, ∀ c ∈ clauses m, satisfied (join u v z) c := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨e,z,p,_⟩ := (bijection m u v r).mp h
    exact ⟨e,z,p⟩
  · rintro ⟨h,z,p⟩
    exact ⟨_,(correct m _).mp p,known h z⟩

end ThreeRows.Joint
