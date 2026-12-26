import Charges
import DiskCuts

/-! Local incidence records. A gap joins two vertically adjacent
strands. Index zero is the exterior at either end of the chain. -/
namespace Morgan.Sweep
open Disk

structure Gap where
  up : Nat
  dn : Nat
  debt : Int
deriving Repr, DecidableEq

def gap (a b : Nat) (d : Int) : Gap :=
  ⟨a,b,if a = 0 ∨ b = 0 then 0 else d⟩

@[simp] theorem unbounded (a : Nat) (d : Int) : gap a 0 d = gap a 0 0 := by simp [gap]
@[simp] theorem exterior (a : Nat) (d : Int) : gap 0 a d = gap 0 a 0 := by simp [gap]

inductive Mark where
  | cap (openLeft : Bool) (a b : Nat)
  | fork (openLeft : Bool) (a b : Nat)
  | pulse (top : Bool) (d : Int) (a a' : Nat)
deriving Repr, DecidableEq

inductive Tile where
  | cap (openLeft : Bool) (i j : Nat)
  | fork (openLeft : Bool) (i j a b : Nat) (s : Int)
  | skip (d : Int) (a b b' : Nat) (s : Int)
  | through (d : Int) (a a' b b' : Nat)
  | finish (d : Int) (a a' : Nat)
deriving Repr, DecidableEq

def Tile.marks : Tile → List Mark
  | .cap op i j => [.cap op i j]
  | .fork op i j .. => [.fork op i j]
  | .skip d _ b b' _ => [.pulse false d b b']
  | .through d a a' b b' => [.pulse true d a a',.pulse false d b b']
  | .finish d a a' => [.pulse true d a a']

-- True denotes use, false denotes production.
def Tile.ports (use : Bool) : Tile → List Gap
  | .cap op i j => if use = op then [] else [gap i j 0]
  | .fork op i j a b s =>
    if use = op then [gap a b s] else [gap a i s,gap j b 0]
  | .skip d a b b' s => if use then [gap a b s] else [gap a b' (s+d)]
  | .through _ a a' b b' => if use then [gap a b 0] else [gap a' b' 0]
  | .finish _ a a' => if use then [gap a 0 0] else [gap a' 0 0]

abbrev Rate := Bool → Gap → Int
abbrev Meter := Int → Rate
abbrev Price := Int → Mark → Int

def Ordered (y : Nat → Nat) (g : Gap) :=
  g.up ≠ 0 → g.dn ≠ 0 → y g.up < y g.dn

def Law (y : Nat → Nat) (p : Meter) :=
  ∀ {g : Gap}, Ordered y g → ∀ {t u}, t < u → p t false g + p u true g ≤ 0

def cost (m : Tile) (p : Rate) (q : Mark → Int) : Int :=
  bill (m.ports true) (p true) + bill (m.ports false) (p false) + bill m.marks q

abbrev Record := Int × Tile
def price (p : Meter) (q : Price) (r : Record) := cost r.2 (p r.1) (q r.1)

def sign (k : Nat) : Int := if k = 0 then 1 else -1

def read (k : Nat) (pos : Bool) (x y : Nat) : Mark :=
  if k = 2 then
    if pos then .cap false x y else .cap true y x
  else if k = 3 then
    if pos then .fork false y x else .fork true x y
  else if pos then .pulse true (sign k) x y else .pulse false (sign k) y x

def letter (o : Outline) (x : Nat) :=
  read (o.atom x) (o.pos x) (o.col x) (o.col (x+1))

structure Port where
  c : Cut
  s : Int
deriving Repr, DecidableEq

def bound (b : Bool) (x y : Nat) (s : Int) :=
  if b then gap x y (-s) else gap y x s

def Port.g (r : Port) (o : Outline) := bound (o.pos r.c.a) (o.col r.c.a) (o.col r.c.b) r.s

def Port.use (r : Port) (o : Outline) := o.pos r.c.a

def face (o : Outline) (p : Rate) (r : Port) := p (r.use o) (r.g o)
def back (o : Outline) (p : Rate) (r : Port) := p (!r.use o) (r.g o)

variable {o : Outline} {E W : List Cut} {y : Nat → Nat}

theorem ordered_port (s : Slots o) (m : Mesh o E) (w : Measured o E W y)
    {r : Port} (mem : r.c ∈ E) : Ordered y (r.g o) := by
  have a := m.good _ mem
  have b : (r.g o).up = source o r.c ∧ (r.g o).dn = target o r.c := by
    unfold Port.g bound source target Cut.top Cut.bot
    cases h : o.pos r.c.a <;> simp [gap]
  unfold Ordered
  rw [b.1,b.2]
  intro x z
  exact w.order.inc ⟨Nat.pos_of_ne_zero x,s.colMax a.max.1⟩
    ⟨Nat.pos_of_ne_zero z,s.colMax a.max.2⟩ ⟨_,mem,rfl,rfl⟩

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | x+1 => total f x + f x
@[simp] theorem total_step (f : Nat → Int) (x : Nat) :
    total f (x+1) = total f x + f x := rfl

end Morgan.Sweep
