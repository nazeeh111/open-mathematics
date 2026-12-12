import Modular
import Fourth

/-! The multiplier cover. The order-six step is supplied separately. -/

namespace Legendre
open Finset

abbrev UnitIndex := ZMod 333

theorem no37four {a b : UnitIndex → ℤ} {u : UnitIndex}
    (h : IsPair a b) (hu : IsUnit u) (f : Common a b u)
    (e : cut37 u = 6) : False := by
  have s := projFixed cut37 hu f.1
  have t := projFixed cut37 hu f.2
  rw [e] at s t
  exact Fourth.impossible ((project_sum p37 a).trans h.2.1)
    ((project_sum p37 b).trans h.2.2.1) (bound37 a (fun i => (h.1 i).1))
    (compression h p37 9 (fibers p37 onto37 9 (by simp [ZMod.card]))) s t

theorem no37nine {a b : UnitIndex → ℤ} {u : UnitIndex}
    (h : IsPair a b) (hu : IsUnit u) (f : Common a b u)
    (e : cut111 u = 16) : False := by
  have s := projFixed cut111 hu f.1
  have t := projFixed cut111 hu f.2
  rw [e] at s t
  exact noCommon16 (necessary111 h) s t

def exponents : List ℕ := [1,2,3,4,5,7,8,9,15,27]
def remaining : List UnitIndex := [1,73,10,100,121,322,211,232]
def groups : List (List UnitIndex) :=
  [[1],[1,73],[1,10,100],[1,121,322],[1,211,232]]

def forbidden (r : UnitIndex) : Prop :=
  r = 112 ∨ cut37 r = 6 ∨ cut111 r = 16 ∨ cut111 r = 64

instance (r : UnitIndex) : Decidable (forbidden r) := by
  unfold forbidden
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem cover : ∀ u : UnitIndex, cut3 u = 1 → cut37 u ≠ 0 →
    u ∈ remaining ∨ (exponents.any fun n => decide (forbidden (u^n))) = true := by decide

def classOf (u : UnitIndex) : List UnitIndex :=
  if u=73 then [1,73]
  else if u=10 ∨ u=100 then [1,10,100]
  else if u=121 ∨ u=322 then [1,121,322]
  else [1,211,232]

theorem among (u : UnitIndex) : classOf u ∈ groups := by
  unfold classOf
  split
  · decide
  split
  · decide
  split <;> decide

set_option maxRecDepth 4000 in
theorem checkClosed : remaining.all (fun u => remaining.all fun v =>
    decide (u ≠ 1 → u*v ∈ remaining → u^2*v ∈ remaining → v ∈ classOf u)) = true := by decide

def shifted (x : UnitIndex → ℤ) (i : UnitIndex) := x (i + center x)

theorem shifted_mass (x : UnitIndex → ℤ) :
    (∑ i, shifted x i) = ∑ i, x i :=
  Equiv.sum_comp (Equiv.addRight (center x)) x

theorem shifted_corr (x : UnitIndex → ℤ) (s : UnitIndex) :
    corr (shifted x) s = corr x s := by
  unfold corr shifted
  exact (sum_congr rfl fun i _ =>
    congrArg (fun j => x (i+center x) * x j) (add_right_comm i s (center x))).trans
    (Equiv.sum_comp (Equiv.addRight (center x)) (fun i => x i * x (i+s)))

theorem shifted_pair {a b : UnitIndex → ℤ} (h : IsPair a b) : IsPair (shifted a) (shifted b) :=
  ⟨fun i => ⟨(h.1 (i + center a)).1,(h.1 (i + center b)).2⟩,
   (shifted_mass a).trans h.2.1, (shifted_mass b).trans h.2.2.1, fun s e =>
    (congrArg₂ (· + ·) (shifted_corr a s) (shifted_corr b s)).trans (h.2.2.2 s e)⟩

def Multiplier (x : UnitIndex → ℤ) (u : UnitIndex) : Prop :=
  ∃ d, ∀ i, x (u*i+d) = x i

theorem center_equiv {x : UnitIndex → ℤ} {u : UnitIndex} (hu : IsUnit u)
    (m : (∑ i, x i)=1) : Multiplier x u ↔ Fixed (shifted x) u := by
  constructor
  · rintro ⟨d,f⟩
    let eu : Equiv.Perm UnitIndex := (Units.mulLeft hu.unit).trans (Equiv.addRight d)
    have p : ∀ i, eu i = u*i+d := fun i => by
      change ↑hu.unit * i + d = _
      rw [hu.unit_spec]
    exact centered _ m eu u d p (fun i => (congrArg x (p i)).trans (f i))
  · intro f
    refine ⟨center x - u*center x, fun i => ?_⟩
    have hi := f (i-center x)
    unfold shifted at hi
    rw [sub_add_cancel, mul_sub] at hi
    rw [show u*i+(center x-u*center x) = u*i-u*center x+center x by ring]
    exact hi

end Legendre
