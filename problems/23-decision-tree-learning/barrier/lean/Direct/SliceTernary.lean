import Direct.TollPrivate

/-! Nonvanishing and the order intervals for increasing essential ternary tables. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

/-- The two extreme values are fixed at 0 and 1. The last three fields
are the values at the indicated pairs. -/
structure Six where
  a : Bool
  b : Bool
  c : Bool
  ab : Bool
  ac : Bool
  bc : Bool
  deriving DecidableEq

namespace Six

def ordered (u v : Six) : Prop :=
  u.a.toNat ≤ v.a.toNat ∧ u.b.toNat ≤ v.b.toNat ∧ u.c.toNat ≤ v.c.toNat ∧
  u.ab.toNat ≤ v.ab.toNat ∧ u.ac.toNat ≤ v.ac.toNat ∧ u.bc.toNat ≤ v.bc.toNat

def increasing (u : Six) : Bool :=
  (!u.a || (u.ab && u.ac)) && (!u.b || (u.ab && u.bc)) &&
    (!u.c || (u.ac && u.bc))

def relevant (u : Six) : Bool :=
  (u.a || !u.bc || (u.b != u.ab) || (u.c != u.ac)) &&
  (u.b || !u.ac || (u.a != u.ab) || (u.c != u.bc)) &&
  (u.c || !u.ab || (u.a != u.ac) || (u.b != u.bc))

def full (u : Six) := increasing u && relevant u

def first (u : Six) := u.a.toNat + u.b.toNat + u.c.toNat

def second (u : Six) := u.ab.toNat + u.ac.toNat + u.bc.toNat

def coeff (u : Six) : ℤ := 1 + (first u : ℤ) - (second u : ℤ)

private theorem cases_six :
    ∀ a b c ab ac bc : Bool,
      let u : Six := ⟨a,b,c,ab,ac,bc⟩
      u.full = true → u.coeff ≠ 0 ∧ (u.first = 0 ∨ u.second = 3) := by
  decide

theorem sign (u : Six) (h : u.full = true) :
    u.coeff ≠ 0 ∧ (u.first = 0 ∨ u.second = 3) :=
  cases_six u.a u.b u.c u.ab u.ac u.bc h

theorem ordered.trans {u v w : Six} (a : ordered u v) (b : ordered v w) :
    ordered u w := by
  unfold ordered at *
  omega

private theorem bool_eq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

theorem same {u v : Six} (h : ordered u v) (k : u.coeff = v.coeff)
    (m : u.first = v.first ∨ u.second = v.second) : u = v := by
  cases u
  cases v
  simp only [ordered, coeff, first, second] at *
  congr 1 <;> apply bool_eq <;> omega

theorem ends {u v : Six} (h : ordered u v) (k : u.coeff = v.coeff)
    (hu : u.full = true) (hv : v.full = true) (n : u ≠ v) :
    u.first = 0 ∧ v.second = 3 := by
  have a := (sign u hu).2
  have b := (sign v hv).2
  have r : ¬(u.first = v.first ∨ u.second = v.second) :=
    fun m => n (same h k m)
  unfold ordered at h
  unfold first second at *
  have x' : v.ab.toNat ≤ 1 := by cases v.ab <;> decide
  have y' : v.ac.toNat ≤ 1 := by cases v.ac <;> decide
  have z' : v.bc.toNat ≤ 1 := by cases v.bc <;> decide
  omega

theorem interval {u v w : Six} (a : ordered u v) (b : ordered v w)
    (hu : u.full = true) (hv : v.full = true) (hw : w.full = true)
    (e : u.coeff = v.coeff) (f : v.coeff = w.coeff) :
    v = u ∨ v = w := by
  by_cases n : u = v
  · exact Or.inl n.symm
  by_cases t : v = w
  · exact Or.inr t
  obtain ⟨_,h⟩ := ends a e hu hv n
  exact Or.inr (same b f (Or.inr (h.trans (ends b f hv hw t).2.symm)))

end Six

end Direct.Slice
