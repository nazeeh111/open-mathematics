import Prophet58.SkewDerivatives

/-! Spatial and variance derivatives with the third coefficient fixed. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal Heat Real

def potential (r b x : ℝ) := call r x + b*slope r x
def first (r b x : ℝ) := point (x/r) + b*bend r x
def second (r b x : ℝ) := phi r x + b*d3 r x
def third (r b x : ℝ) := slope r x + b*d4 r x
def fourthD (r b x : ℝ) := bend r x + b*d5 r x

variable {r v : ℝ}

theorem potential_x (hr : 0 < r) (b x : ℝ) :
    HasDerivAt (potential r b) (first r b x) x :=
  (call_x hr x).add ((slope_x hr x).const_mul b)

theorem first_x (hr : 0 < r) (b x : ℝ) :
    HasDerivAt (first r b) (second r b x) x :=
  (point_x r x).add ((bend_x hr x).const_mul b)

theorem second_x (hr : 0 < r) (b x : ℝ) :
    HasDerivAt (second r b) (third r b x) x :=
  (phi_x r x).add ((d3_x hr x).const_mul b)

theorem third_x (hr : 0 < r) (b x : ℝ) :
    HasDerivAt (third r b) (fourthD r b x) x :=
  (slope_x hr x).add ((d4_x hr x).const_mul b)

theorem potential_v (hv : 0 < v) (b x : ℝ) :
    HasDerivAt (fun u => potential (√u) b x) (second (√v) b x/2) v := by
  convert (call_v hv x).add ((slope_v hv x).const_mul b) using 1
  unfold second
  ring

theorem second_v (hv : 0 < v) (b x : ℝ) :
    HasDerivAt (fun u => second (√u) b x) (fourthD (√v) b x/2) v := by
  convert (phi_v hv x).add ((d3_v hv x).const_mul b) using 1
  unfold fourthD
  ring

end
end Prophet58.Skew
