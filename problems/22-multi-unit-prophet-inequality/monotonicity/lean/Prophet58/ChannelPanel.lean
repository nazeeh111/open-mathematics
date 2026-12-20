import Prophet58.ChannelBlend

/-! Shape, speed and jump tests on consecutive spline control rows. -/
namespace Prophet58.Channel
open Form

def size : ℕ := 125000
def priceUnit : ℕ := 100000000000000
def largest : ℕ := 15000000000

structure Stage where
  tick : ℕ
  log : ℕ
  jump : ℕ
  lo : ℕ
  hi : ℕ
  knots : ℕ

structure Step where
  mid : ℕ
  rise : ℕ
  endRise : ℕ
  dest : Stage

structure Instance where
  zone : Band
  cap : ℕ
  prices : Prices

def Stage.arg (u : Stage) (d : Instance) := u.tick - 800*(1+2*d.cap)

def Stage.allowed (u : Stage) (d : Instance) : Bool :=
  let b := d.zone
  let r := u.arg d
  decide (u.tick ≤ T ∧ u.log < 256*S ∧ u.jump ≤ S ∧
    r*(256*S+u.log)^128 ≤ T*(256*S-u.log)^128 ∧
    T*S ≤ T*u.jump + r*(S+u.log) ∧
    u.lo/S+2 ≤ b.offset ∧ u.hi/S+2 ≤ b.offset ∧
    (b.R*u.jump)^2 ≤ b.low*u.lo^2 ∧
    (b.R*u.jump)^2 ≤ b.high*u.hi^2)

namespace Band

def aff (n x d t : ℕ) : Bool :=
  le n (row n x (d+1) - row n x d) (lit n t) &&
  le n (lit n t) (row n x (d+1) - row n x d)

def shape (b : Band) (x : ℕ) : Bool :=
  let o := b.offset
  let n := b.len
  decide (b.J*U ≤ entry x (2*b.J+o)) &&
  aff o x 0 0 && aff (n-2*b.J) x (2*b.J+o) U &&
  le n (times 2 (b.col x o)) (b.col x (o-1) + b.col x (o+1))

def gradient (b : Band) (width z a c : ℕ) :=
  times (2*T*S) (b.col c b.offset - b.col a b.offset) -
    lit b.len (b.R*U*width*z)

end Band

namespace Step

def slab (u : Stage) (v : Step) : Slab :=
  ⟨u.knots,v.mid,v.dest.knots,v.dest.tick-u.tick⟩

def start (b : Band) (u : Stage) (v : Step) :=
  b.gradient (v.dest.tick-u.tick) v.rise u.knots v.mid

def stop (b : Band) (u : Stage) (v : Step) :=
  b.gradient (v.dest.tick-u.tick) v.endRise v.mid v.dest.knots

def test (d : Instance) (u : Stage) (v : Step) : Bool :=
  let b := d.zone
  let s := slab u v
  decide (u.tick < v.dest.tick ∧ v.rise ≤ v.endRise) &&
    v.dest.allowed d && b.shape v.mid && b.shape v.dest.knots &&
    le b.len (b.col u.knots b.offset) (b.col v.mid b.offset) &&
    le b.len (b.col v.mid b.offset) (b.col v.dest.knots b.offset) &&
    le b.len (stop b u v) (start b u v) &&
    b.panel s ⟨u.lo,v.dest.lo,b.low⟩ d.prices largest &&
    b.panel s ⟨u.hi,v.dest.hi,b.high⟩ d.prices largest

def linked (b : Band) (u : Stage) (v w : Step) : Bool :=
  decide (v.endRise ≤ w.rise) &&
    le b.len (times (v.dest.tick-u.tick) (start b v.dest w))
      (times (w.dest.tick-v.dest.tick) (stop b u v))

def initial (d : Instance) (u : Stage) : Bool :=
  decide (u.tick=0) && u.allowed d && d.zone.shape u.knots

def chain (d : Instance) (u : Stage) : List Step → Bool
  | [] => false
  | [v] => test d u v
  | v::w::xs => test d u v && linked d.zone u v w && chain d v.dest (w::xs)

def done (d : Instance) (v : Step) (height slope : ℕ) : Bool :=
  let b := d.zone
  let x := v.dest.knots
  let i := b.J+b.offset
  decide (v.dest.tick=T ∧ v.endRise ≤ slope ∧
    S*(entry x (i-1)+6*entry x i+entry x (i+1)) ≤ 8*b.R*U*height)

end Step
end Prophet58.Channel
