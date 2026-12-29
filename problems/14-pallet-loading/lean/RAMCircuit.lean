import RAMExecution

/-! A uniformity check for the arithmetic circuit. Its only
data-dependent iterations are the proved Euclidean and accelerated
interval subroutines. In particular, there is no constructor for an
arbitrary function followed by a constant-cost write. -/

namespace PalletLoading.Waste.RAM
abbrev Index := Board → ℕ
abbrev Family (α : Type) [Width α] (k : Index) := (p : Board) → Reg α (k p)

/-- Finite register expressions with five input wires. Width indices
describe the proof and are erased from the arithmetic program. -/
inductive Fixed : {α : Type} → [_w : Width α] → {k : Index} → Family α k → Prop where
  | input : Fixed (fun p => initial p.W p.H p.a p.b p.n)
  | literal (n : ℕ) (h : n<32) : Fixed (fun _ => imm n h)
  | yes : Fixed (fun _ => Reg.yes)
  | no : Fixed (fun _ => Reg.no)
  | cast {α : Type} [Width α] {i j : Index} {x : Family α i} :
      Fixed x → (le : ∀ p, i p≤j p) → Fixed (fun p => (x p).widen (le p))
  | pair {α β : Type} [Width α] [Width β] {i j : Index}
      {x : Family α i} {y : Family β j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).pair (y p))
  | select {α : Type} [Width α] {i j k : Index} {g : Family Bool i}
      {x : Family α j} {y : Family α k} :
      Fixed g → Fixed x → Fixed y → Fixed (fun p => (g p).select (x p) (y p))
  | board {i j k l m : Index} {x : Family ℕ i} {y : Family ℕ j}
      {u : Family ℕ k} {v : Family ℕ l} {n : Family ℕ m} :
      Fixed x → Fixed y → Fixed u → Fixed v → Fixed n →
        Fixed (fun p => Reg.board (x p) (y p) (u p) (v p) (n p))
  | target {i j k l : Index} {x : Family ℕ i} {y : Family ℕ j}
      {u : Family ℤ k} {v : Family ℤ l} :
      Fixed x → Fixed y → Fixed u → Fixed v →
        Fixed (fun p => Reg.target (x p) (y p) (u p) (v p))
  | interval {i j : Index} {x : Family ℕ i} {a b : Family ℕ j} :
      Fixed x → Fixed a → Fixed b → Fixed (fun p => Reg.interval (x p) (a p) (b p))
  | W {i : Index} {x : Family Board i} : Fixed x → Fixed (fun p => (x p).W)
  | H {i : Index} {x : Family Board i} : Fixed x → Fixed (fun p => (x p).H)
  | a {i : Index} {x : Family Board i} : Fixed x → Fixed (fun p => (x p).a)
  | b {i : Index} {x : Family Board i} : Fixed x → Fixed (fun p => (x p).b)
  | n {i : Index} {x : Family Board i} : Fixed x → Fixed (fun p => (x p).n)
  | c {i : Index} {x : Family Target i} : Fixed x → Fixed (fun p => (x p).c)
  | d {i : Index} {x : Family Target i} : Fixed x → Fixed (fun p => (x p).d)
  | C {i : Index} {x : Family Target i} : Fixed x → Fixed (fun p => (x p).C)
  | D {i : Index} {x : Family Target i} : Fixed x → Fixed (fun p => (x p).D)
  | L {i : Index} {x : Family Gap i} : Fixed x → Fixed (fun p => (x p).L)
  | Q {i : Index} {x : Family Gap i} : Fixed x → Fixed (fun p => (x p).Q)
  | U {i : Index} {x : Family Gap i} : Fixed x → Fixed (fun p => (x p).U)
  | V {i : Index} {x : Family Gap i} : Fixed x → Fixed (fun p => (x p).V)
  | toInt {i : Index} {x : Family ℕ i} : Fixed x → Fixed (fun p => (x p).toInt)
  | unsigned {i : Index} {x : Family ℤ i} : Fixed x → Fixed (fun p => (x p).unsigned)
  | search {i : Index} {x : Family Board i} : Fixed x → Fixed (fun p => (x p).search)
  | plus {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).plus (y p))
  | minus {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).minus (y p))
  | mul {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).mul (y p))
  | div {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).div (y p))
  | modulo {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).modulo (y p))
  | lo {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).lo (y p))
  | hi {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).hi (y p))
  | leN {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).leN (y p))
  | ltN {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).ltN (y p))
  | eqN {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).eqN (y p))
  | gcd {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).gcd (y p))
  | inverse {i j : Index} {x : Family ℕ i} {y : Family ℕ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).inverse (y p))
  | addZ {i j : Index} {x : Family ℤ i} {y : Family ℤ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).addZ (y p))
  | subZ {i j : Index} {x : Family ℤ i} {y : Family ℤ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).subZ (y p))
  | mulZ {i j : Index} {x : Family ℤ i} {y : Family ℤ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).mulZ (y p))
  | divZ {i j : Index} {x : Family ℤ i} {y : Family ℤ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).divZ (y p))
  | modZ {i j : Index} {x : Family ℤ i} {y : Family ℤ j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).modZ (y p))
  | both {i j : Index} {x : Family Bool i} {y : Family Bool j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).both (y p))
  | either {i j : Index} {x : Family Bool i} {y : Family Bool j} :
      Fixed x → Fixed y → Fixed (fun p => (x p).either (y p))

namespace Fixed
variable {i j : Index} {P : Family Board i} {x : Family ℕ i} {y : Family ℕ j}

theorem imm32 (n : ℕ) (h : n<32 := by decide) :
    Fixed (fun _ => imm n h) := .literal n h

theorem dvdN (f : Fixed x) (g : Fixed y) :
    Fixed (fun p => (x p).dvdN (y p)) :=
  (g.modulo f).eqN (imm32 0)

theorem companion (f : Fixed x) (g : Fixed y) :
    Fixed (fun p => (x p).companion (y p)) :=
  (((f.inverse g).mulZ g.toInt).subZ (f.gcd g).toInt).divZ f.toInt

theorem sort (h : Fixed P) : Fixed (fun p => (P p).sort) :=
  board (h.W.hi h.H) (h.W.lo h.H) h.a h.b h.n

#print axioms companion
#print axioms sort
end Fixed
end PalletLoading.Waste.RAM
