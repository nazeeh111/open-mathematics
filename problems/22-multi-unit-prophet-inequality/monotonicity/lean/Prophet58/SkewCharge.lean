import Prophet58.SkewCube

/-! The seven fourth-order and mixed terms in the normalized estimate.
Their common upper bound is verified separately in each ordering of the
action probability and the comparison threshold. -/
namespace Prophet58.Skew
noncomputable section

def yCoef (p g : ℝ) := p+(1-2*p)*g
def zCoef (p g : ℝ) := 1-p*g*(2-g)
def gain (c : ℝ) := 54/1000+43/1000*c
def penalty (p : ℝ) := 15/1000+42/1000*p

def charge (p c g u : ℝ) :=
  22/100/24*p*g^2*(1-3*p*(1-p))+
  43/100/4*c*p*g^2*yCoef p g+
  22/100*(3/5)/4*c^2*g^2*zCoef p g+
  2/5/6*c*p*g*(1-g)+
  56/100/12*c*(4/7)*g^2*((2*u-p-c)*zCoef p g+p*(1-g)*(1-p*(1-g)))+
  1/30*p*g*(1-2*p*(1-p)+3*c*(1-g))+
  1/30*(4/7)^2*c*g^3*p*(1-p*g+3*c*(1-g)*(1+(1-2*p)*g))

end
end Prophet58.Skew
