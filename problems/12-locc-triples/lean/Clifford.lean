import Std.Tactic

namespace LOCC
namespace Clifford

abbrev Gaussian := Int × Int
abbrev Matrix (n : Nat) := Fin n → Fin n → Gaussian

def add (a b : Gaussian) : Gaussian := (a.1 + b.1, a.2 + b.2)
def neg (a : Gaussian) : Gaussian := (-a.1, -a.2)
def conj (a : Gaussian) : Gaussian := (a.1, -a.2)
def mul (a b : Gaussian) : Gaussian :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def identity (i j : Fin n) : Gaussian := if i = j then (1, 0) else (0, 0)

def X : Matrix 2 := fun i j => if i = j then (0, 0) else (1, 0)
def Y : Matrix 2 := fun i j =>
  if i = j then (0, 0) else if i = 0 then (0, -1) else (0, 1)
def Z : Matrix 2 := fun i j =>
  if i = j then if i = 0 then (1, 0) else (-1, 0) else (0, 0)

def tensor (a b : Matrix 2) : Matrix 4 := fun i j =>
  mul (a ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩)
      (b ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩)

def compose (a b : Matrix 4) : Matrix 4 := fun i j =>
  add (add (mul (a i 0) (b 0 j)) (mul (a i 1) (b 1 j)))
      (add (mul (a i 2) (b 2 j)) (mul (a i 3) (b 3 j)))

def generator (g : Fin 5) : Matrix 4 :=
  if g = 0 then tensor X identity
  else if g = 1 then tensor Y identity
  else if g = 2 then tensor Z X
  else if g = 3 then tensor Z Y
  else tensor Z Z

def trace (a : Matrix 4) : Gaussian :=
  add (add (a 0 0) (a 1 1)) (add (a 2 2) (a 3 3))

theorem hermitian :
    ∀ (g : Fin 5) (i j : Fin 4), generator g i j = conj (generator g j i) := by
  decide

theorem square :
    ∀ (g : Fin 5) (i j : Fin 4), compose (generator g) (generator g) i j = identity i j := by
  decide

theorem anticommute :
    ∀ (g h : Fin 5), g ≠ h → ∀ (i j : Fin 4),
      compose (generator g) (generator h) i j =
        neg (compose (generator h) (generator g) i j) := by
  decide

theorem trace_generator :
    ∀ g : Fin 5, trace (generator g) = (0, 0) := by
  decide

theorem trace_products :
    ∀ g h : Fin 5, trace (compose (generator g) (generator h)) =
      if g = h then (4, 0) else (0, 0) := by
  decide

theorem imaginary_product_hermitian :
    ∀ (g h : Fin 5), g ≠ h → ∀ (i j : Fin 4),
      mul (0, 1) (compose (generator g) (generator h) i j) =
        conj (mul (0, 1) (compose (generator g) (generator h) j i)) := by
  decide

end Clifford
end LOCC
