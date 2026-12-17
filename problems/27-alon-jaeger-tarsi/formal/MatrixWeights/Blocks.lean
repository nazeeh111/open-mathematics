import MatrixWeights.CyclicWeights
import MatrixWeights.TraceBounds

/-!
# Data and integer tests for a system of lines and planes

Use one index for each singleton and two copies of the plane index
for the direction slots. A third copy indexes the off-diagonal entries.
-/
namespace AJT.Weights

abbrev Slots (s m : ℕ) := Fin s ⊕ Fin m ⊕ Fin m
abbrev Vars (s m : ℕ) := Fin s ⊕ Fin m ⊕ Fin m ⊕ Fin m

structure Geometry (p s m d : ℕ) where
  singles : Fin s → ZMod p
  planes : Fin m → ZMod p
  v : Fin s → Fin d → ℤ
  f : Fin m → Fin d → ℤ
  g : Fin m → Fin d → ℤ

structure Scalars (p s m : ℕ) where
  line : Fin s → ZMod p → ℤ
  x : Fin m → ZMod p → ℤ
  y : Fin m → ZMod p → ℤ
  t : Fin m → ZMod p → ℤ

namespace Geometry
variable {p s m d : ℕ} (G : Geometry p s m d)
def labels : Slots s m → ZMod p :=
  Sum.elim G.singles (Sum.elim G.planes G.planes)
def dir : Slots s m → Fin d → ℤ := Sum.elim G.v (Sum.elim G.f G.g)
def letters : Vars s m → ZMod p :=
  Sum.elim G.singles (Sum.elim G.planes (Sum.elim G.planes G.planes))
def coeff (i j : Fin d) : Vars s m → ℤ :=
  Sum.elim (fun a => G.v a i * G.v a j)
    (Sum.elim (fun a => G.f a i * G.f a j)
      (Sum.elim (fun a => G.g a i * G.g a j)
        (fun a => G.f a i * G.g a j + G.f a j * G.g a i)))

def dualTest (v : Slots s m → Fin d → ℤ) (k : ℤ) : Bool :=
  (k != 0) && allF fun i => allF fun j =>
    (sumF (fun a => v (.inl a) i * G.v a j) +
      (sumF (fun a => v (.inr (.inl a)) i * G.f a j) +
       sumF (fun a => v (.inr (.inr a)) i * G.g a j))) == if i = j then k else 0

end Geometry

namespace Scalars
variable {p s m d : ℕ} [NeZero p]
def rows (r : Scalars p s m) : Vars s m → ZMod p → ℤ :=
  Sum.elim r.line (Sum.elim r.x (Sum.elim r.y r.t))
def symmetric (r : ZMod p → ℤ) : Bool := allZ fun k => r (-k) == r k
def pos (c e : ℕ → ℤ) (r : Scalars p s m) : Bool :=
  (allF fun i => decide (0 < lower c e (r.line i)) && symmetric (r.line i)) &&
    allF fun i =>
      let x := lower c e (r.x i)
      let y := lower c e (r.y i)
      let t := max |lower c e (r.t i)| |upper c e (r.t i)|
      (symmetric (r.x i) && symmetric (r.y i) && symmetric (r.t i)) &&
        decide (0 < x) && decide (0 < y) && decide (t*t < x*y)

def zeroAt (G : Geometry p s m d) (b : ZMod p) (r : Scalars p s m)
    (i j : Fin d) : Bool :=
  allZ fun k =>
    sumF (fun a => G.v a i * G.v a j * r.line a (k - G.singles a * b)) +
    (sumF (fun a => G.f a i * G.f a j * r.x a (k - G.planes a * b)) +
    (sumF (fun a => G.g a i * G.g a j * r.y a (k - G.planes a * b)) +
     sumF (fun a => (G.f a i * G.g a j + G.f a j * G.g a i) *
       r.t a (k - G.planes a * b)))) == 0

def zeroTest (G : Geometry p s m d) (b : ZMod p) (r : Scalars p s m) : Bool :=
  allF fun i => allF fun j => decide (i < j) || zeroAt G b r i j

end Scalars
end AJT.Weights
