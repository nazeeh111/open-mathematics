import SupportClip

/-! A normalized modular inequality is linear on either side of the
diagonal of a closed unit square. Closed edges matter because moving
to a vertex may change one of the integer quotients. -/

namespace PalletLoading.Support.Vertex
open Lines

variable {k l m z w X Y p q : ℕ}

private theorem loss_at {x y : ℕ} (hx : p*m+x=X) (hy : q*m+y=Y)
    (bx : x≤m) (by' : y≤m) :
    bar X Y m = min (x*y) ((m-x)*(m-y)) := by
  rcases eq_or_lt_of_le bx with ex|lx
  · rw [← hx,ex,bar,show (p*m+m)%m=0 by rw [mul_comm p,Nat.mul_add_mod,Nat.mod_self]]
    simp
  rcases eq_or_lt_of_le by' with ey|ly
  · rw [← hy,ey,bar,show (q*m+m)%m=0 by rw [mul_comm q,Nat.mul_add_mod,Nat.mod_self]]
    simp
  rw [bar,← hx,← hy,mul_comm p m,mul_comm q m,Nat.mul_add_mod,Nat.mul_add_mod,
    Nat.mod_eq_of_lt lx,Nat.mod_eq_of_lt ly]

/-- Both branches are strict failures. -/
private theorem loss_iff (hm : 0<m)
    (px : p*m≤X) (px' : X≤(p+1)*m) (qy : q*m≤Y) (qy' : Y≤(q+1)*m) :
    ¬ k*(z*m)+l*(m*w)+bar X Y m ≤ X*Y ↔
    q*X+p*Y < k*z+l*w+p*q*m ∧
    (q+1)*X+(p+1)*Y < k*z+l*w+(p+1)*(q+1)*m := by
  let x := X-p*m
  let y := Y-q*m
  have hx : p*m+x=X := Nat.add_sub_of_le px
  have hy : q*m+y=Y := Nat.add_sub_of_le qy
  have bx : x≤m := by rw [add_mul,one_mul] at px'; omega
  have by' : y≤m := by rw [add_mul,one_mul] at qy'; omega
  have gx : X+(m-x)=(p+1)*m := by rw [add_mul,one_mul]; omega
  have gy : Y+(m-y)=(q+1)*m := by rw [add_mul,one_mul]; omega
  have first : X*Y+p*q*m*m=(q*X+p*Y)*m+x*y := by
    rw [← hx,← hy]
    ring
  have last : X*Y+(p+1)*(q+1)*m*m=((q+1)*X+(p+1)*Y)*m+(m-x)*(m-y) := by
    calc
      _ = X*Y+(X+(m-x))*(Y+(m-y)) := by rw [gx,gy]; ring
      _ = (Y+(m-y))*X+(X+(m-x))*Y+(m-x)*(m-y) := by ring
      _ = _ := by rw [gx,gy]; ring
  have branch (i j c : ℕ) (eq : X*Y+i*j*m*m=(j*X+i*Y)*m+c) :
      X*Y < k*(z*m)+l*(m*w)+c ↔ j*X+i*Y < k*z+l*w+i*j*m := by
    have e : (j*X+i*Y)*m < (k*z+l*w+i*j*m)*m ↔ j*X+i*Y < k*z+l*w+i*j*m :=
      Nat.mul_lt_mul_right hm
    rw [add_mul (k*z+l*w),show (k*z+l*w)*m=k*(z*m)+l*(m*w) by ring] at e
    omega
  rw [← branch p q _ first,← branch (p+1) (q+1) _ last]
  rw [loss_at hx hy bx by']
  omega

/-- At a point on the lower triangle the first branch suffices. -/
theorem lower (hm : 0<m)
    (px : p*m≤X) (px' : X≤(p+1)*m) (qy : q*m≤Y) (qy' : Y≤(q+1)*m)
    (low : X+Y≤(p+q+1)*m) :
    ¬ k*(z*m)+l*(m*w)+bar X Y m ≤ X*Y ↔
      q*X+p*Y < k*z+l*w+p*q*m := by
  rw [loss_iff hm px px' qy qy']
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rw [show (q+1)*X+(p+1)*Y=q*X+p*Y+(X+Y) by ring,
    show k*z+l*w+(p+1)*(q+1)*m=k*z+l*w+p*q*m+(p+q+1)*m by ring]
  omega

/-- On the upper triangle the other branch suffices. -/
theorem upper (hm : 0<m)
    (px : p*m≤X) (px' : X≤(p+1)*m) (qy : q*m≤Y) (qy' : Y≤(q+1)*m)
    (high : (p+q+1)*m≤X+Y) :
    ¬ k*(z*m)+l*(m*w)+bar X Y m ≤ X*Y ↔
      (q+1)*X+(p+1)*Y < k*z+l*w+(p+1)*(q+1)*m := by
  rw [loss_iff hm px px' qy qy']
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [show (q+1)*X+(p+1)*Y=q*X+p*Y+(X+Y) by ring,
    show k*z+l*w+(p+1)*(q+1)*m=k*z+l*w+p*q*m+(p+q+1)*m by ring] at h
  omega

#print axioms lower
#print axioms upper
end PalletLoading.Support.Vertex
