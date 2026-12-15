import LineBasis

/-! Classification of the reciprocal line lattices up to isometry.
The coordinates of an isometry are specified on twice the two
coordinate vectors, which belong to every lattice. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section


lemma atom_sign {s : ℤ} (i : ℤ) (hs : s=1 ∨ s= -1) : red (atom i s)=z i := by
  rcases hs with rfl|rfl
  · exact red_atom _
  · have e : atom i (-1)= -(atom i 1) := by
      ext j
      rw [Finsupp.neg_apply,atom_at,atom_at];split <;> simp
    rw [e,map_neg,red_atom]
    exact neg_eq_of_add_eq_zero_left (self_sum _)

lemma gram_double (a b : R) : gram (2*a) (2*b)=4*gram a b := by
  simp only [gram,map_mul,map_ofNat]
  ring

lemma four_nz : (4:R)≠0 := by
  rw [show (4:R)=2*2 by ring]
  exact mul_ne_zero two_nonzero two_nonzero

namespace Line

def matchRatio (L K : Line) :=
  ∃ i, K.code L.x (z i*L.y) ∨ K.code L.y (z i*L.x)

def sends (L K : Line) :=
  ∃ a b c d : R, gram a b=4 ∧ gram c d=4 ∧ rev a*c+rev b*d=0 ∧
    (∀ u v, L.lat u v → ∃ x y, a*u+c*v=2*x ∧ b*u+d*v=2*y ∧ K.lat x y)

def isometric (L K : Line) := L.sends K ∧ K.sends L

variable {L K : Line}

lemma match_symm (h : L.matchRatio K) : K.matchRatio L := by
  obtain ⟨i,e|e⟩:=h
  · refine ⟨-i,Or.inl ?_⟩
    unfold code at e ⊢
    calc
      _ = z (-i) * (K.y*L.x) := by ring
      _ = _ := by
        rw [←e,mul_left_comm (z (-i)),z_cancel,mul_comm]
  · refine ⟨i,Or.inr ?_⟩
    unfold code at e ⊢
    calc
      _ = K.x*(z i*L.x) := by ring
      _ = _ := by rw [e,mul_comm]

lemma scalar_shift {x y a b : B} {i : ℤ} (hx : x≠0)
    (h : K.code x (z i*y)) (e : x*b=y*a) :
    K.code a (z i*b) := by
  unfold code at h ⊢
  apply mul_left_cancel₀ hx
  calc
    _ = K.x*(z i*(x*b)) := by ring
    _ = _ := by rw [e,←mul_assoc (z i),←mul_assoc K.x,h];ring

lemma suffices_ratio (h : L.matchRatio K) : L.sends K := by
  obtain ⟨i,e⟩:=h
  have g := unit_power i 1 (Or.inl rfl)
  rcases e with e|e
  · refine ⟨2*1,2*0,2*0,2*atom i 1,?_,?_,?_,?_⟩
    · rw [gram_double];simp [gram]
    · rw [gram_double];simp [gram,g]
    · simp
    · intro x y t
      refine ⟨x,atom i 1*y,by ring,by ring,?_⟩
      unfold lat
      rw [map_mul,red_atom]
      exact scalar_shift L.hx e t
  · refine ⟨2*0,2*atom i 1,2*1,2*0,?_,?_,?_,?_⟩
    · rw [gram_double];simp [gram,g]
    · rw [gram_double];simp [gram]
    · simp
    · intro x y t
      refine ⟨y,atom i 1*x,by ring,by ring,?_⟩
      unfold lat
      rw [map_mul,red_atom]
      exact scalar_shift L.hy e (Eq.symm t)

lemma four_unit (hn : ¬K.basic) {a b : R} (h : K.lat a b) (g : gram a b=4) :
    ∃ u v, a=2*u ∧ b=2*v ∧ gram u v=1 := by
  have mass4 : mass a b=4 := by
    rw [←gram_zero,g,show (4:R)=((4:ℕ):R) by rfl,AddMonoidAlgebra.natCast_def,
      AddMonoidAlgebra.single_apply,if_pos rfl]
    rfl
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩:=divisible hn h mass4.le
  refine ⟨u,v,hu,hv,?_⟩
  rw [hu,hv,gram_double] at g
  exact mul_left_cancel₀ four_nz (g.trans (mul_one _).symm)

lemma undo_shift {i j : ℤ} {u v : B}
    (h : K.code (z i*u) (z j*v)) : K.code u (z (j-i)*v) := by
  unfold code at h ⊢
  apply mul_left_cancel₀ (z_ne i)
  calc
    _ = K.x*((z i*z (j-i))*v) := by ring
    _ = K.x*(z j*v) := by rw [z_mul,show i+(j-i)=j by omega]
    _ = _ := by rw [h];ring

lemma necessary_ratio (hn : ¬K.basic) (h : L.sends K) : L.matchRatio K := by
  obtain ⟨a,b,c,d,g,g',p,map⟩:=h
  have ta : K.lat a b := by
    obtain ⟨u,v,ma,mb,e⟩:=map (2*1) (2*0) (L.even _ _)
    have au : a=u := mul_left_cancel₀ two_nonzero (by rw [←ma];ring)
    have bv : b=v := mul_left_cancel₀ two_nonzero (by rw [←mb];ring)
    rw [au,bv];exact e
  have tb : K.lat c d := by
    obtain ⟨u,v,ma,mb,e⟩:=map (2*0) (2*1) (L.even _ _)
    have cu : c=u := mul_left_cancel₀ two_nonzero (by rw [←ma];ring)
    have dv : d=v := mul_left_cancel₀ two_nonzero (by rw [←mb];ring)
    rw [cu,dv];exact e
  obtain ⟨r,s,ar,bs,rs⟩:=four_unit hn ta g
  obtain ⟨t,w,ct,dw,tw⟩:=four_unit hn tb g'
  obtain ⟨u,hu⟩:=red_lift L.x
  obtain ⟨v,hv⟩:=red_lift L.y
  obtain ⟨x,y,mx,my,e⟩:=map u v (by unfold lat code;rw [hu,hv,mul_comm])
  have ex : x=r*u+t*v := mul_left_cancel₀ two_nonzero (by rw [←mx,ar,ct];ring)
  have ey : y=s*u+w*v := mul_left_cancel₀ two_nonzero (by rw [←my,bs,dw];ring)
  have orth : rev r*t+rev s*w=0 := by
    rw [ar,bs,ct,dw,map_mul,map_mul,map_ofNat] at p
    apply mul_left_cancel₀ four_nz
    rw [mul_zero,←p]
    ring
  unfold lat at e
  rw [ex,ey,map_add,map_add,map_mul,map_mul,map_mul,map_mul,hu,hv] at e
  obtain ⟨i,k,hk,p1|p1⟩:=one_pair rs <;>
    obtain ⟨j,l,hl,p2|p2⟩:=one_pair tw
  · rw [p1.2,p2.2,map_zero,zero_mul,add_zero] at orth
    simp [gram,p1.2] at rs
    simp [gram,p2.2] at tw
    rcases mul_eq_zero.mp orth with z|z
    · rw [z,mul_zero] at rs; exact (zero_ne_one rs).elim
    · rw [z,zero_mul] at tw; exact (zero_ne_one tw).elim
  · rw [p1.1,p1.2,p2.1,p2.2,atom_sign i hk,atom_sign j hl,
      map_zero,zero_mul,zero_mul,add_zero,zero_add] at e
    exact ⟨j-i,Or.inl (undo_shift e)⟩
  · rw [p1.1,p1.2,p2.1,p2.2,atom_sign i hk,atom_sign j hl,
      map_zero,zero_mul,zero_mul,add_zero,zero_add] at e
    exact ⟨i-j,Or.inr (undo_shift e)⟩
  · rw [p1.1,p2.1,map_zero,zero_mul,zero_add] at orth
    simp [gram,p1.1] at rs
    simp [gram,p2.1] at tw
    rcases mul_eq_zero.mp orth with z|z
    · rw [z,mul_zero] at rs; exact (zero_ne_one rs).elim
    · rw [z,zero_mul] at tw; exact (zero_ne_one tw).elim

theorem classification : L.isometric K ↔ L.matchRatio K := by
  constructor
  · intro h
    by_cases k : K.basic
    · by_cases l : L.basic
      · obtain ⟨i,hi⟩:=l
        obtain ⟨j,hj⟩:=k
        refine ⟨j-i,Or.inl ?_⟩
        unfold code
        rw [hi,hj,←mul_assoc (z _),z_mul,sub_add_cancel]
        ring
      · exact match_symm (necessary_ratio l h.2)
    · exact necessary_ratio k h.1
  · intro h
    exact ⟨suffices_ratio h,suffices_ratio (match_symm h)⟩

end Line

#print axioms Line.classification

end
end GolayNeighbour
