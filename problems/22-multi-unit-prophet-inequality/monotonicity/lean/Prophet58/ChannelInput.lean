import Prophet58.ChannelPanel

/-! Inputs for a range of capacities. An exponent field j represents
power j+1. -/
namespace Prophet58.Channel

def lines (points : List (ℕ × ℕ × ℕ)) : Prices :=
  points.map fun a => (a.1,a.2.1)

def side (j μ p c x : ℕ) : Bool :=
  decide (c*priceUnit*U^(j+1)+P*μ*j*x^(j+1) ≤ μ*(j+1)*p*x^j*U)

def beyond (j μ x : ℕ) : Bool :=
  decide (largest*priceUnit*U^j ≤ P*(j+1)*μ*x^j)

def slopeChain (j μ p x : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => beyond j μ x
  | (q,c,y)::ps => decide (p ≤ q) && side j μ q c x && side j μ q c y &&
      slopeChain j μ q y ps

def slopeTest (j μ : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (p,c,x)::ps => decide (c = 0) && side j μ p c x && slopeChain j μ p x ps

def riseTop (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (l+i)*size*riseTop l i

def riseBase (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => l*(size-i)*riseBase l i

structure Meta where
  zone : Band
  cap : ℕ
  j : ℕ
  mu : ℕ
  rates : List (ℕ × ℕ × ℕ)
  height : ℕ
  slope : ℕ
  loss : ℕ
  rate : ℕ
  bill : ℕ
  sq : ℕ
  ex : ℕ
  inv : ℕ

def Meta.task (m : Meta) : Instance := ⟨m.zone,m.cap,lines m.rates⟩

def Meta.ok (m : Meta) : Bool :=
  let b := m.zone
  let u := b.high
  let d := 8*m.cap
  let e := m.ex
  decide (5 ≤ b.low ∧ b.low ≤ u ∧ u ≤ 4449 ∧ u ≤ m.cap^2 ∧ 1 ≤ b.R ∧ 1 ≤ b.J ∧
    2*b.J+1 ≤ 4*b.R ∧ m.j+1 ≤ size ∧ 0 < m.j ∧ 0 < m.mu ∧
    m.sq^2*(size+u) ≤ S^2*size ∧ e^2*u*(size+u) ≤ S^2*size ∧
    m.inv^2*u ≤ S^2 ∧ d ≤ S ∧ 1 ≤ m.loss ∧
    100000*S^2*m.loss + m.sq*(1500*e^2 + 10000*d*e + 10300*d^2) ≤
      m.sq*(15265*S^2 + 11750*e*S) ∧
    S*S ≤ m.rate*S+m.loss*m.inv ∧
    S*m.mu*riseTop b.low (m.j+1) ≤ m.bill*priceUnit*riseBase b.low (m.j+1) ∧
    (S/500)*S*size + m.height*S*size + m.slope*S + m.rate*m.bill*size ≤
      m.loss*S*size) && slopeTest m.j m.mu m.rates

end Prophet58.Channel
