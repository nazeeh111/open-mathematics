import Prophet58.ChannelSlope

/-! The same price inequalities are tested across every space cell.
All decisions in these tests use natural numbers. -/
namespace Prophet58.Channel
open Form

structure Slab where
  a : ℕ
  b : ℕ
  c : ℕ
  width : ℕ

structure Bound where
  left : ℕ
  right : ℕ
  k : ℕ

abbrev Prices := List (ℕ × ℕ)

namespace Band

def blend (j : ℕ) (x y : Form) : Form :=
  times (3-j) x + times j y

def drift (b : Band) (d : Slab) (j : ℕ) (mid : Bool) : Form :=
  let a := b.control d.a mid
  let m := b.control d.b mid
  let c := b.control d.c mid
  times 2 (blend j (m-a) (c-m))

def lowerRow (d : Slab) (j : ℕ) :=
  if j=0 then d.a else if j=1 then d.b else d.c

def upperRow (d : Slab) (j : ℕ) :=
  if j ≤ 1 then d.a else if j=2 then d.b else d.c

def need (b : Band) (d : Slab) (e : Bound) (j : ℕ) (mid l r : Bool) : Form :=
  times (b.numer*e.k)
    (blend j (b.excess (lowerRow d j) e.left mid l)
      (b.excess (upperRow d j) e.right mid r))

def den (b : Band) := 6*b.R*U*S*S*b.denom

def support (b : Band) (d : Slab) (q y : Form) (p c : ℕ) : Bool :=
  le b.len (times (d.width*p) q)
    (times (P*T*S*S*b.denom) y + lit b.len (d.width*b.den*c))

def validAt (b : Band) (d : Slab) (q y : Form) (p : Prices) (limitQ : ℕ) : Bool :=
  le b.len (times P q) (lit b.len (b.den*limitQ)) &&
    p.all (fun z => b.support d q y z.1 z.2)

def vertex (b : Band) (d : Slab) (e : Bound) (prices : Prices)
    (limitQ j : ℕ) (mid l r : Bool) : Bool :=
  let q := b.need d e j mid l r
  let y := b.drift d j mid
  b.validAt d q y prices limitQ

def edge (b : Band) (d : Slab) (e : Bound) (prices : Prices) (limitQ j : ℕ) : Bool :=
  b.vertex d e prices limitQ j false false false &&
  b.vertex d e prices limitQ j true false false &&
  b.vertex d e prices limitQ j true true false &&
  b.vertex d e prices limitQ j true false true &&
  b.vertex d e prices limitQ j true true true

def panel (b : Band) (d : Slab) (e : Bound) (prices : Prices) (limitQ : ℕ) : Bool :=
  b.edge d e prices limitQ 0 && b.edge d e prices limitQ 1 &&
    b.edge d e prices limitQ 2 && b.edge d e prices limitQ 3

end Band
end Prophet58.Channel
