import Prophet58.ChannelGuard

/-! The unsigned entries are stored separately for the positive and
negative terms. Besides the complete row of bits, a form keeps a
uniform bound used to rule out carries. -/
namespace Prophet58.Channel

def limit : ℕ := 2^54-1

def entry (x i : ℕ) : ℕ := digit x i &&& limit

structure Form where
  p : ℕ
  q : ℕ
  bound : ℕ

namespace Form

def row (n x d : ℕ) : Form :=
  ⟨(x >>> (256*d)) &&& copies limit n, 0, limit⟩

def lit (n c : ℕ) : Form := ⟨copies c n,0,c⟩

def plus (x y : Form) : Form :=
  ⟨x.p+y.p,x.q+y.q,x.bound+y.bound⟩

def flip (x : Form) : Form := ⟨x.q,x.p,x.bound⟩

def times (c : ℕ) (x : Form) : Form :=
  ⟨c*x.p,c*x.q,c*x.bound⟩

instance : Add Form := ⟨plus⟩
instance : Neg Form := ⟨flip⟩
instance : Sub Form := ⟨fun x y => x + (-y)⟩

def nonneg (n : ℕ) (x : Form) : Bool :=
  decide (x.bound < flag) && test n x.q x.p

def le (n : ℕ) (x y : Form) : Bool := nonneg n (y-x)

end Form
end Prophet58.Channel
