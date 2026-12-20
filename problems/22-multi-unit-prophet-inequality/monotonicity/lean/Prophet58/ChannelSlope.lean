import Prophet58.ChannelForm

/-! Space coefficients for a translated quadratic spline. -/
namespace Prophet58.Channel
open Form

def S : ℕ := 1000000
def T : ℕ := 100000000
def U : ℕ := 100000000000
def P : ℕ := 1000000000

structure Band where
  low : ℕ
  high : ℕ
  R : ℕ
  J : ℕ

namespace Band

def len (b : Band) := 2*b.J + b.R/2 + 4
def offset (b : Band) := b.R/2 + 4
def denom (b : Band) := 16*b.low*b.high
def numer (b : Band) := b.denom + (b.high-b.low)^2

def col (b : Band) (x d : ℕ) := row b.len x d

/-- Twice the control ordinate at a left edge or at the middle. -/
def control (b : Band) (x : ℕ) (mid : Bool) : Form :=
  if mid then times 2 (b.col x b.offset)
  else b.col x (b.offset-1) + b.col x b.offset

def speed (b : Band) (x : ℕ) (mid : Bool) : Form :=
  if mid then b.col x (b.offset+1) - b.col x (b.offset-1)
  else times 2 (b.col x b.offset - b.col x (b.offset-1))

/-- The shift is in millionths of a cell. At the middle use both
endpoint slopes of the translated quadratic. -/
def shifted (b : Band) (x v : ℕ) (mid right : Bool) : Form :=
  let m := b.offset - v/S - 2 + (if right then 1 else 0)
  let r := v%S
  let z := S-r
  let a := b.col x m
  let c := b.col x (m+1)
  let d := b.col x (m+2)
  let value := times (r*r) a + times (S*S+2*r*z) c + times (z*z) d
  let slope := times (r*S) (c-a) + times (z*S) (d-c)
  if mid then (if right then value - slope else value + slope) else value

def excess (b : Band) (x v : ℕ) (mid right : Bool) : Form :=
  b.shifted x v mid right + times (v*S) (b.speed x mid) -
    times (S*S) (b.control x mid)

end Band
end Prophet58.Channel
