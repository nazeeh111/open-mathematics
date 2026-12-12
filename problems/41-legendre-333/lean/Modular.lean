import Kernel

namespace Legendre
open Finset

/-- Literal invariance after centering the rows. -/
def Fixed {n : ℕ} (x : ZMod n → ℤ) (u : ZMod n) : Prop :=
  ∀ i, x (u*i) = x i

def Common (a b : ZMod 333 → ℤ) (u : ZMod 333) : Prop :=
  Fixed a u ∧ Fixed b u

theorem Fixed.mul {x : ZMod 333 → ℤ} {u v : ZMod 333} (h : Fixed x u) (k : Fixed x v) :
    Fixed x (u*v) := fun i => by rw [mul_assoc, h _, k _]

theorem Fixed.pow {x : ZMod 333 → ℤ} {u : ZMod 333} (h : Fixed x u) (n : ℕ) :
    Fixed x (u^n) := by
  induction n with
  | zero => intro i; simp
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Common.mul {a b : ZMod 333 → ℤ} {u v : ZMod 333} (h : Common a b u)
    (k : Common a b v) : Common a b (u*v) :=
  ⟨h.1.mul k.1, h.2.mul k.2⟩

theorem Common.pow {a b : ZMod 333 → ℤ} {u : ZMod 333} (h : Common a b u) (n : ℕ) :
    Common a b (u^n) := ⟨h.1.pow n, h.2.pow n⟩

theorem projFixed {n : ℕ} [NeZero n] (π : ZMod 333 →+* ZMod n)
    {x : ZMod 333 → ℤ} {u : ZMod 333} (hu : IsUnit u) (hf : Fixed x u) :
    Fixed (project π.toAddMonoidHom x) (π u) := by
  let a := hu.unit
  let b := (hu.map π).unit
  have ha : (a : ZMod 333) = u := hu.unit_spec
  have hb : (b : ZMod n) = π u := (hu.map π).unit_spec
  have eq : ∀ i, π (Units.mulLeft a i) = Units.mulLeft b (π i) := by
    intro i
    change π ((a : ZMod 333)*i) = (b : ZMod n)*π i
    rw [map_mul, ha, hb]
  have f : ∀ i, x (Units.mulLeft a i) = x i := by
    intro i
    change x ((a : ZMod 333)*i) = _
    rw [ha, hf i]
  intro s
  rw [← hb]
  exact project_permute π.toAddMonoidHom x (Units.mulLeft a) (Units.mulLeft b) eq f s

abbrev cut3 : ZMod 333 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 333) (ZMod 3)
abbrev cut9 : ZMod 333 →+* ZMod 9 := ZMod.castHom (by decide : 9 ∣ 333) (ZMod 9)
abbrev cut37 : ZMod 333 →+* ZMod 37 := ZMod.castHom (by decide : 37 ∣ 333) (ZMod 37)
abbrev cut111 : ZMod 333 →+* ZMod 111 := ZMod.castHom (by decide : 111 ∣ 333) (ZMod 111)

theorem twoSquares (m n : ℤ) (e : m^2+n^2=668) : False := by
  have bad : ∀ i j : ZMod 16, i^2+j^2 ≠ 668 := by decide
  have z := congrArg (fun a : ℤ => (a : ZMod 16)) e
  simp only [Int.cast_add, Int.cast_pow, Int.cast_ofNat] at z
  exact bad m n z

theorem oddEnergy {x : ZMod 3 → ℤ} (mass : (∑ i, x i)=1) (f : Fixed x (-1)) :
    3*corr x 0-1=2*(x 0-x 1)^2 := by
  have r : x 2 = x 1 := (congrArg x (show (2:ZMod 3) = -1*1 by decide)).trans (f 1)
  rw [sum3, r] at mass
  rw [energy3, r]
  have hm := congrArg (fun i : ℤ => i^2) mass
  dsimp at hm
  nlinarith

theorem commonModThree {a b : ZMod 333 → ℤ} {u : ZMod 333}
    (h : IsPair a b) (hu : IsUnit u) (f : Common a b u) : cut3 u = 1 := by
  have unit : cut3 u ≠ 0 := (hu.map cut3).ne_zero
  have cases : ∀ i : ZMod 3, i≠0 → i=1 ∨ i= -1 := by decide
  rcases cases _ unit with e|e
  · exact e
  let π := cut3.toAddMonoidHom
  have onto : Function.Surjective π := fun t => ⟨(t.val : ZMod 333), by simp [π, cut3]⟩
  have hv : corr (project π a) 0 + corr (project π b) 0 = 446 :=
    compression h π 111 (fibers π onto 111 (by simp [ZMod.card])) 0
  have fa := projFixed cut3 hu f.1
  have fb := projFixed cut3 hu f.2
  rw [e] at fa fb
  have ya := oddEnergy ((project_sum π a).trans h.2.1) fa
  have yb := oddEnergy ((project_sum π b).trans h.2.2.1) fb
  exact (twoSquares (project π a 0-project π a 1) (project π b 0-project π b 1)
    (by linarith)).elim

end Legendre
