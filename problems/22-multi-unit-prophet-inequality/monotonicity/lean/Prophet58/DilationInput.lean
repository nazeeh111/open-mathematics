import Prophet58.DilationBill

/-! Supplemental scalar inputs. The spatial and temporal certificates
in the existing table are used without alteration. -/
namespace Prophet58.Dilation
open Channel

structure Slower where
  l : ℕ
  u : ℕ
  B : ℕ
  radius : ℕ
  shift : ℕ
  eps : ℕ
  log : ℕ
  rho : ℕ
  d : ℕ
  ex : ℕ
  sq : ℕ
  inv : ℕ
  loss : ℕ
  rate : ℕ
  bill : ℕ

def Slower.ok (r : Slower) (m : Meta) :=
  let c := r.radius
  let e := r.ex
  let B := r.B
  decide (m.zone.low ≤ r.l ∧ r.l ≤ r.u ∧ r.u ≤ m.zone.high ∧
    2000 ≤ B ∧ B ≤ 56000 ∧ m.j+1 ≤ B ∧ r.u ≤ c^2 ∧
    0 < r.eps ∧ r.eps < S ∧ S*10^r.log ≤ 27^r.log*r.eps ∧
    0 < r.rho ∧ r.rho+(1+r.log)*r.eps ≤ S ∧
    (2*m.zone.J+1)*c*S ≤ 2*m.zone.R*r.shift*r.rho ∧
    (r.shift+1)*S ≤ B*(r.eps+8*(1+2*m.cap)) ∧
    c*S ≤ B*r.d ∧ r.d ≤ S ∧
    r.inv^2*r.u ≤ S^2 ∧ r.sq^2*(B+r.u) ≤ S^2*B ∧ e^2*r.u*(B+r.u) ≤ S^2*B ∧
    100000*S^2*r.loss + r.sq*(1500*e^2+10000*r.d*e+10300*r.d^2) ≤
      r.sq*(15265*S^2+11750*e*S) ∧
    S*S ≤ r.rate*S+r.loss*r.inv ∧
    m.mu*S^(m.j+1)*upper B r.l (m.j+1) ≤
      priceUnit*r.bill*(S-r.eps)^m.j*lower B r.l (m.j+1) ∧
    100*r.rho*B + m.height*S*B + m.slope*S + r.rate*r.bill*B ≤ r.rho*r.loss*B)

structure Checks (r : Slower) (m : Meta) : Prop where
  lo : m.zone.low ≤ r.l
  ordered : r.l ≤ r.u
  hi : r.u ≤ m.zone.high
  b : 2000 ≤ r.B
  top : r.B ≤ 56000
  degree : m.j+1 ≤ r.B
  cap : r.u ≤ r.radius^2
  positive : 0 < r.eps
  short : r.eps < S
  logarithm : S*10^r.log ≤ 27^r.log*r.eps
  wide : 0 < r.rho
  scale : r.rho+(1+r.log)*r.eps ≤ S
  left : (2*m.zone.J+1)*r.radius*S ≤ 2*m.zone.R*r.shift*r.rho
  time : (r.shift+1)*S ≤ r.B*(r.eps+8*(1+2*m.cap))
  upperD : r.radius*S ≤ r.B*r.d
  maxD : r.d ≤ S
  inverse : r.inv^2*r.u ≤ S^2
  factor : r.sq^2*(r.B+r.u) ≤ S^2*r.B
  lowerE : r.ex^2*r.u*(r.B+r.u) ≤ S^2*r.B
  target : 100000*S^2*r.loss + r.sq*(1500*r.ex^2+10000*r.d*r.ex+10300*r.d^2) ≤
      r.sq*(15265*S^2+11750*r.ex*S)
  rate : S*S ≤ r.rate*S+r.loss*r.inv
  power : m.mu*S^(m.j+1)*upper r.B r.l (m.j+1) ≤
      priceUnit*r.bill*(S-r.eps)^m.j*lower r.B r.l (m.j+1)
  cost : 100*r.rho*r.B + m.height*S*r.B + m.slope*S + r.rate*r.bill*r.B ≤ r.rho*r.loss*r.B

theorem checks {r : Slower} {m : Meta} (e : r.ok m = true) : Checks r m := by
  simp only [Slower.ok,decide_eq_true_eq] at e
  rcases e with ⟨a,b,c,d,f,g,h,i,j,k,l,n,o,p,q,s,t,u,v,w,x,y,z⟩
  exact ⟨a,b,c,d,f,g,h,i,j,k,l,n,o,p,q,s,t,u,v,w,x,y,z⟩

end Prophet58.Dilation
