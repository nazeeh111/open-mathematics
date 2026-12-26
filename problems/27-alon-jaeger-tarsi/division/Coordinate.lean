import Std

/-! Write elements of the truncated symmetric algebra in powers
of a chosen nonzero coordinate. The remaining coefficient algebra
may have arbitrary relations. Only the zero element is needed. -/
namespace AJT.Division

variable {R : Type} [Zero R]
abbrev Coeff (R : Type) := Fin 5 → R

/-- Multiplication by the chosen coordinate modulo its fifth power. -/
def mul (f : Coeff R) : Coeff R
  | 0 => 0
  | 1 => f 0
  | 2 => f 1
  | 3 => f 2
  | 4 => f 3

def mul4 (f : Coeff R) := mul (mul (mul (mul f)))

theorem high (f : Coeff R) :
    mul4 f 0 = 0 ∧ mul4 f 1 = 0 ∧ mul4 f 2 = 0 ∧
    mul4 f 3 = 0 ∧ mul4 f 4 = f 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem nil (f : Coeff R) : mul (mul4 f) = fun _ => 0 := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

theorem agree (f g : Coeff R) (h : mul f = mul g) :
    f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 :=
  ⟨congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4⟩

theorem annihilator (f : Coeff R) :
    mul f = (fun _ => 0) ↔ ∃ g, f = mul4 g := by
  constructor
  · intro h
    refine ⟨fun _ => f 4, ?_⟩
    funext i
    match i with
    | 0 => exact congrFun h 1
    | 1 => exact congrFun h 2
    | 2 => exact congrFun h 3
    | 3 => exact congrFun h 4
    | 4 => rfl
  · rintro ⟨g,rfl⟩
    exact nil g

/-- After cancellation one may change only the coefficient
of degree four in the chosen coordinate. -/
theorem cancel [Sub R] (self : ∀ t : R, t-t = 0)
    (f g : Coeff R) (h : mul f = mul g) :
    ∃ q, (fun i => f i - g i) = mul4 q := by
  apply (annihilator _).mp
  obtain ⟨a,b,c,d⟩ := agree f g h
  funext i
  match i with
  | 0 => rfl
  | 1 => exact (congrArg (fun x => x - g 0) a).trans (self _)
  | 2 => exact (congrArg (fun x => x - g 1) b).trans (self _)
  | 3 => exact (congrArg (fun x => x - g 2) c).trans (self _)
  | 4 => exact (congrArg (fun x => x - g 3) d).trans (self _)

#print axioms high
#print axioms nil
#print axioms agree
#print axioms annihilator
#print axioms cancel

end AJT.Division
