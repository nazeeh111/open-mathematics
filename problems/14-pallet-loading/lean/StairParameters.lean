import StairScale
import StairBound

/-! The width divides into complete groups, a moving part of width e,
and a positive number of fixed horizontal columns. Expressing the
horizontal count as a sum avoids subtraction in the construction. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs

structure Parameters (d g q e : ℕ) : Prop extends Scale d g where
  pos : 0<e
  smallStep : e+2≤d
  room : q<g

def fixedCols (d g q e : ℕ) := (d-1)*(g-q)-e
def peak (d q e : ℕ) := d*q+e
def horizontal (d g q e : ℕ) := (d+2)*fixedCols d g q e+(d-1)*q+2*e
def vertical (d q e : ℕ) := d*peak d q e

variable {d g q e : ℕ}

theorem Parameters.space (p : Parameters d g q e) : e<(d-1)*(g-q) := by
  have h := Nat.le_mul_of_pos_right (d-1) (Nat.sub_pos_of_lt p.room)
  have := p.smallStep
  omega

theorem Parameters.nonempty (p : Parameters d g q e) : 0<fixedCols d g q e :=
  Nat.sub_pos_of_lt p.space

theorem Parameters.sum (p : Parameters d g q e) :
    fixedCols d g q e+e+(d-1)*q=(d-1)*g := by
  rw [fixedCols,Nat.sub_add_cancel p.space.le,← mul_add,Nat.sub_add_cancel p.room.le]

theorem Parameters.count (p : Parameters d g q e) :
    horizontal d g q e=(d+2)*(d-1)*g-(d^2-1)*q-d*e ∧
    vertical d q e=d^2*q+d*e := by
  have h : d^2-1=(d-1)*(d+1) := by
    have eq : (d-1)*(d+1)+1=d^2 := by
      linarith only [congrArg (fun x => x*(d+1)) p.toScale.step]
    omega
  have eq : horizontal d g q e+(d^2-1)*q+d*e=(d+2)*(d-1)*g := by
    rw [h,horizontal]
    linarith only [congrArg (fun x => (d+2)*x) p.sum]
  exact ⟨by omega,by unfold vertical peak; ring⟩

theorem Parameters.weight (p : Parameters d g q e) :
    d*fixedCols d g q e+(d-1)*peak d q e+e=columns d g := by
  unfold columns peak
  linarith only [congrArg (fun x => d*x) p.sum,congrArg (fun x => x*e) p.toScale.step]

theorem Parameters.threshold (p : Parameters d g q e) :
    Threshold (columns d g) d d (d-1) (horizontal d g q e) (vertical d q e)
      (fixedCols d g q e) (peak d q e) (peak d q e) := by
  refine ⟨p.toScale.hd,p.toScale.hd,p.nonempty,?_,rfl,?_,?_,?_⟩
  · unfold horizontal vertical peak columns
    linarith only [congrArg (fun x => d*(d+1)*x) p.sum,
      congrArg (fun x => d*e*x) p.toScale.step]
  · have pos := p.pos
    have w := p.weight
    omega
  · rw [mul_add (d-1),mul_one]
    have := p.smallStep
    have w := p.weight
    omega
  · rw [mul_add d,mul_one]
    have := p.smallStep
    have w := p.weight
    omega

theorem Parameters.gap (p : Parameters d g q e) :
    horizontal d g q e+vertical d q e+(g-q)=(d+2)*(d-1)*g+g := by
  unfold horizontal vertical peak
  have qg := Nat.sub_add_cancel p.room.le
  have step := p.toScale.step
  have f := congrArg (fun x => (d+2)*x) p.sum
  have t := congrArg (fun x => (d+1)*q*x) step
  linarith only [f,t,qg]

#print axioms Parameters.count
#print axioms Parameters.threshold
#print axioms Parameters.gap
end PalletLoading.Support.Sampling.Profile.Stairs
