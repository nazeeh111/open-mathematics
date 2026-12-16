import RepresentTwo

/-! Elementary changes of basis lift an arbitrary line over the binary
Laurent fraction field. No assumption of a specified Bézout column is needed. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section


def width (x : B) : ℕ :=
  if h : x.support.Nonempty then
    (x.support.max' h - x.support.min' h + 1).toNat
  else 0

lemma z_left (i : ℤ) (a : B) (j : ℤ) : (z i*a) j=a (-i+j) := by
  rw [z,AddMonoidAlgebra.single_mul_apply,one_mul]

lemma reduce_width {x y : B} (hx : x ≠ 0) (hy : y ≠ 0)
    (le : width y ≤ width x) : ∃ k, width (x+z k*y)<width x := by
  have px:=Finsupp.support_nonempty_iff.mpr hx
  have py:=Finsupp.support_nonempty_iff.mpr hy
  let a:=x.support.min' px
  let b:=x.support.max' px
  let c:=y.support.min' py
  let d:=y.support.max' py
  have lo : a≤b := min'_le _ _ (max'_mem _ px)
  have ly : c≤d := min'_le _ _ (max'_mem _ py)
  have bound : d-c≤b-a := by
    rw [width,width,dif_pos py,dif_pos px] at le
    change (d-c+1).toNat ≤ (b-a+1).toNat at le
    omega
  let k:=a-c
  refine ⟨k,?_⟩
  have window (j : ℤ) (hj : j∈(x+z k*y).support) : a<j ∧ j≤b := by
    rw [Finsupp.mem_support_iff,add_at,z_left] at hj
    have ne : j≠a := by
      intro e
      subst j
      have ea : x a=1:=bit _ (Finsupp.mem_support_iff.mp (min'_mem _ px))
      have ec : y c=1:=bit _ (Finsupp.mem_support_iff.mp (min'_mem _ py))
      rw [show -k+a=c by unfold k;omega,ea,ec] at hj
      exact hj (by decide)
    by_cases m : j∈x.support
    · have l : a≤j:=min'_le _ _ m
      have r : j≤b:=le_max' _ _ m
      omega
    rw [Finsupp.not_mem_support_iff.mp m,zero_add] at hj
    have t:=Finsupp.mem_support_iff.mpr hj
    have l : c≤ -k+j:=min'_le _ _ t
    have r : -k+j≤d:=le_max' _ _ t
    unfold k at l r
    omega
  rw [width,width,dif_pos px]
  split
  · next p =>
    have s:=window _ (min'_mem _ p)
    have t:=window _ (max'_mem _ p)
    change _ < (b-a+1).toNat
    omega
  · change 0 < (b-a+1).toNat
    omega

def liftCol (x y : B) :=
  ∃ a b c d : R, a*d-b*c=1 ∧ x*red b=y*red a

lemma lift_swap {x y : B} (h : liftCol x y) : liftCol y x := by
  obtain ⟨a,b,c,d,u,v⟩:=h
  exact ⟨b,a,-d,-c,by rw [←u];ring,v.symm⟩

lemma lift_reduce {x y : B} (k : ℤ) (h : liftCol (x+z k*y) y) :
    liftCol x y := by
  obtain ⟨a,b,c,d,u,v⟩:=h
  refine ⟨a-atom k 1*b,b,c-atom k 1*d,d,by rw [←u];ring,?_⟩
  rw [map_sub,map_mul,red_atom,mul_sub,←v,add_mul]
  ring

theorem lift_any (x y : B) : liftCol x y := by
  by_cases h : x=0
  · exact ⟨0,1,-1,0,by ring,by rw [h,map_zero,zero_mul,mul_zero]⟩
  by_cases t : y=0
  · exact ⟨1,0,0,1,by ring,by rw [t,map_zero,mul_zero,zero_mul]⟩
  rcases le_total (width y) (width x) with le|le
  · obtain ⟨k,sm⟩:=reduce_width h t le
    exact lift_reduce k (lift_any (x+z k*y) y)
  · obtain ⟨k,sm⟩:=reduce_width t h le
    exact lift_swap (lift_reduce k (lift_any (y+z k*x) x))
termination_by width x + width y
decreasing_by all_goals omega

lemma dot_even {L : Line} {a b c d : R} (h : L.lat a b) (k : L.lat c d) :
    (2:R) ∣ rev a*c + rev b*d := by
  have t := congrArg flip (show L.x*red b=L.y*red a from h)
  rw [map_mul,map_mul] at t
  change L.x*red d=L.y*red c at k
  apply (red_zero _).mp
  rw [map_add,map_mul,map_mul,red_rev,red_rev,sum_eq]
  apply mul_left_cancel₀ (mul_ne_zero L.hx (flip_nz L.hx))
  calc
    _ = (L.y*flip L.y)*(flip (red a)*red c) := by rw [←L.eq]
    _ = (flip L.y*flip (red a))*(L.y*red c) := by ring
    _ = (flip L.x*flip (red b))*(L.x*red d) := by rw [t,k]
    _ = _ := by ring

lemma form_of_basis {L : Line} {a b c d : R}
    (h : L.lat a b) (k : L.lat c d) (t : a*d-b*c=2) :
    ∃ H : Form, H.Chart L a b c d := by
  obtain ⟨p,hp⟩:=dot_even h h
  obtain ⟨q,hq⟩:=dot_even h k
  obtain ⟨r,hr⟩:=dot_even k k
  have hr' {s m n : R} (eq : rev m*m+rev n*n=2*s) : rev s=s := by
    apply mul_left_cancel₀ two_nonzero
    rw [←eq,←map_ofNat rev 2,←map_mul,←eq]
    simp only [map_add,map_mul,double_rev]
    ring
  have ht : rev (a*d-b*c)=2 := by rw [t,map_ofNat]
  have hq' : rev c*a+rev d*b=2*rev q := by
    rw [←map_ofNat rev 2,←map_mul,←hq]
    simp only [map_mul,map_add,double_rev]
    ring
  have de : p*r-q*rev q=1 := by
    apply mul_left_cancel₀ (mul_ne_zero two_nonzero two_nonzero)
    calc
      _ = (2*p)*(2*r)-(2*q)*(2*rev q) := by ring
      _ = rev (a*d-b*c)*(a*d-b*c) := by
        rw [←hp,←hr,←hq,←hq']
        simp only [map_sub,map_mul]
        ring
      _ = _ := by rw [ht,t,mul_one]
  let H : Form := ⟨p,q,r,hr' hp,hr' hr,de⟩
  refine ⟨H,t,Line.det_two t h k,?_⟩
  intro x y u v
  calc
    _ = rev x*((rev a*a+rev b*b)*u+(rev a*c+rev b*d)*v) +
        rev y*((rev c*a+rev d*b)*u+(rev c*c+rev d*d)*v) := by
          simp only [map_add,map_mul];ring
    _ = _ := by rw [hp,hq,hq',hr];simp only [Form.inner,H];ring

theorem line_realized (L : Line) :
    ∃ (H : Form) (a b c d : R), H.Chart L a b c d ∧ H.represents 2 := by
  obtain ⟨a,b,c,d,det,h⟩:=lift_any L.x L.y
  have t : a*(2*d)-b*(2*c)=2 := by
    calc
      _ = 2*(a*d-b*c) := by ring
      _ = 2 := by rw [det,mul_one]
  obtain ⟨H,e⟩:=form_of_basis (L:=L) (a:=a) (b:=b) h (L.even c d) t
  have m : L.lat 2 0 := by simpa using L.even 1 0
  obtain ⟨u,v,hu,hv⟩:=(e.image _ _).mp m
  refine ⟨H,a,b,2*c,2*d,e,u,v,?_⟩
  apply mul_left_cancel₀ two_nonzero
  rw [←e.pairing,hu,hv,map_ofNat,mul_zero,add_zero]

#print axioms lift_any
#print axioms line_realized

end
end GolayNeighbour
