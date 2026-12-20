import Petersen

namespace FourFlows

open Colour

/-- Each row of the conjunction is the constraint at the next surviving
    vertex in increasing order. The internal variables carry edge endpoints. -/
def portsA (p0 p1 p2 p3 p4 : Colour) : Prop :=
  ∃ e16 e23 e27 e34 e38 e49 e57 e58 e68 e69 e79 : Colour,
    proper p0 p2 e16 = true ∧
    proper p1 e23 e27 = true ∧
    proper e23 e34 e38 = true ∧
    proper p4 e34 e49 = true ∧
    proper p3 e57 e58 = true ∧
    proper e16 e68 e69 = true ∧
    proper e27 e57 e79 = true ∧
    proper e38 e58 e68 = true ∧
    proper e49 e69 e79 = true

theorem rowA12311 : portsA a b c a a := by
  exact ⟨b, a, c, c, b, b, b, c, a, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowA12322 : portsA a b c b b := by
  exact ⟨b, a, c, c, b, a, a, c, a, c, b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowA12333 : portsA a b c c c := by
  exact ⟨b, a, c, b, c, a, a, b, a, c, b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each row of the conjunction is the constraint at the next surviving
    vertex in increasing order. The internal variables carry edge endpoints. -/
def portsB (p0 p1 p2 p3 p4 : Colour) : Prop :=
  ∃ e12 e16 e27 e34 e38 e49 e57 e58 e68 e69 e79 : Colour,
    proper p2 e12 e16 = true ∧
    proper p0 e12 e27 = true ∧
    proper p1 e34 e38 = true ∧
    proper p4 e34 e49 = true ∧
    proper p3 e57 e58 = true ∧
    proper e16 e68 e69 = true ∧
    proper e27 e57 e79 = true ∧
    proper e38 e58 e68 = true ∧
    proper e49 e69 e79 = true

theorem rowB12113 : portsB a b a a c := by
  exact ⟨c, b, b, a, c, b, c, b, a, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowB12131 : portsB a b a c a := by
  exact ⟨c, b, b, c, a, b, a, b, c, a, c,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowB12223 : portsB a b b b c := by
  exact ⟨c, a, b, a, c, b, c, a, b, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowB12232 : portsB a b b c b := by
  exact ⟨c, a, b, c, a, a, a, b, c, b, c,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowB12311 : portsB a b c a a := by
  exact ⟨b, a, c, c, a, b, b, c, b, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowB12322 : portsB a b c b b := by
  exact ⟨b, a, c, c, a, a, a, c, b, c, b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowB12333 : portsB a b c c c := by
  exact ⟨b, a, c, a, c, b, b, a, b, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each row of the conjunction is the constraint at the next surviving
    vertex in increasing order. The internal variables carry edge endpoints. -/
def portsC (p0 p1 p2 p3 : Colour) : Prop :=
  ∃ e23 e27 e34 e38 e49 e57 e58 e68 e69 e79 : Colour,
    proper p2 e23 e27 = true ∧
    proper e23 e34 e38 = true ∧
    proper p1 e34 e49 = true ∧
    proper p0 e57 e58 = true ∧
    proper p3 e68 e69 = true ∧
    proper e27 e57 e79 = true ∧
    proper e38 e58 e68 = true ∧
    proper e49 e69 e79 = true

theorem rowC1111 : portsC a a a a := by
  exact ⟨b, c, c, a, b, b, c, b, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowC1122 : portsC a a b b := by
  exact ⟨a, c, c, b, b, b, c, a, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each row of the conjunction is the constraint at the next surviving
    vertex in increasing order. The internal variables carry edge endpoints. -/
def portsD (p0 p1 p2 p3 p4 p5 : Colour) : Prop :=
  ∃ e16 e34 e38 e49 e57 e58 e68 e69 e79 : Colour,
    proper p0 p3 e16 = true ∧
    proper p4 e34 e38 = true ∧
    proper p2 e34 e49 = true ∧
    proper p1 e57 e58 = true ∧
    proper e16 e68 e69 = true ∧
    proper p5 e57 e79 = true ∧
    proper e38 e58 e68 = true ∧
    proper e49 e69 e79 = true

theorem rowD311113 : portsD c a a a a c := by
  exact ⟨b, c, b, b, b, c, a, c, a,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowD311131 : portsD c a a a c a := by
  exact ⟨b, b, a, c, c, b, c, a, b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowD322113 : portsD c b b a a c := by
  exact ⟨b, c, b, a, a, c, a, c, b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowD322131 : portsD c b b a c a := by
  exact ⟨b, a, b, c, c, a, c, a, b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowD333113 : portsD c c c a a c := by
  exact ⟨b, b, c, a, a, b, a, c, b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rowD333131 : portsD c c c a c a := by
  exact ⟨b, a, b, b, b, a, c, a, c,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FourFlows
