import BinaryLine

/-! The ratio of two binary Laurent polynomials describes the entire
image of a matrix of determinant two. The source form is recovered
by polarizing this image. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section


lemma two_nonzero : (2:R) ≠ 0 := by
  intro h
  have t := congrArg (fun x : R => x 0) h
  change (((2:ℕ):R) 0)=(0:ℤ) at t
  rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply,if_pos rfl] at t
  omega

lemma red_two : red 2 = 0 := (red_zero 2).mpr dvd_rfl

lemma two_zero : (2:B) = 0 := by simpa only [map_ofNat] using red_two

lemma self_sum (a : B) : a+a = 0 := by rw [← two_mul,two_zero,zero_mul]

lemma sum_eq {a b : B} : a+b = 0 ↔ a=b := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (self_sum b).symm)
  · rintro rfl; exact self_sum a

lemma red_gram {a b : R} (h : (2:R) ∣ gram a b) :
    red a * flip (red a) = red b * flip (red b) := by
  have e := (red_zero _).mpr h
  rw [gram,map_add,map_mul,map_mul,red_rev,red_rev,sum_eq] at e
  exact e

lemma flip_nz {a : B} (ha : a ≠ 0) : flip a ≠ 0 := by
  intro h; exact ha (by rw [←flip_twice a,h,map_zero])

lemma agree_zero {a b : B} (eq : a * flip a = b * flip b) :
    a = 0 ↔ b = 0 := by
  constructor
  · intro az; by_contra ne
    rw [az,zero_mul] at eq
    exact mul_ne_zero ne (flip_nz ne) eq.symm
  · intro bz; by_contra ne
    rw [bz,zero_mul] at eq
    exact mul_ne_zero ne (flip_nz ne) eq

lemma Line.cross {L : Line} {a b c d : B} (h : L.code a b) (k : L.code c d) :
    a*d=b*c := by
  unfold Line.code at h k
  apply mul_left_cancel₀ L.hx
  rw [mul_left_comm L.x a d,k,← mul_assoc L.x b c,h]
  ring

lemma Line.closed {L : Line} {a b c d : R} (h : L.lat a b) (k : L.lat c d)
    (u v : R) : L.lat (a*u+c*v) (b*u+d*v) := by
  unfold Line.lat Line.code at h k ⊢
  rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,mul_add,mul_add,
    ←mul_assoc,←mul_assoc L.x,←mul_assoc L.y,←mul_assoc L.y,h,k]

lemma Line.zero (L : Line) : L.lat 0 0 := by
  simp [lat,code]

lemma Line.even (L : Line) (a b : R) : L.lat (2*a) (2*b) := by
  unfold lat code
  rw [map_mul,map_mul,red_two,zero_mul,zero_mul,mul_zero,mul_zero]

lemma Line.det_two {L : Line} {a b c d : R}
    (det : a*d-b*c=2) (h : L.lat a b) (k : L.lat c d) (x y : R) :
    L.lat x y ↔ ∃ u v, a*u+c*v=x ∧ b*u+d*v=y := by
  constructor
  · intro e
    have dvd {p q : R} (r : L.lat p q) : (2:R) ∣ p*y-q*x := by
      apply (red_zero _).mp
      rw [map_sub,map_mul,map_mul,sub_eq_zero]
      exact Line.cross r e
    obtain ⟨u,hu⟩:=dvd_neg.mpr (dvd k)
    obtain ⟨v,hv⟩:=dvd h
    have d2 : (2:R) ≠ 0 := two_nonzero
    refine ⟨u,v,mul_left_cancel₀ d2 ?_,mul_left_cancel₀ d2 ?_⟩
    · rw [mul_add,mul_left_comm 2 a,mul_left_comm 2 c,←hu,←hv,←det]
      ring
    · rw [mul_add,mul_left_comm 2 b,mul_left_comm 2 d,←hu,←hv,←det]
      ring
  · rintro ⟨u,v,rfl,rfl⟩
    exact Line.closed h k u v

lemma choose_line {a b c d : R} (det : a*d-b*c=2) (m : (2:R) ∣ gram a b)
    (n : (2:R) ∣ gram c d) : ∃ L : Line, L.lat a b ∧ L.lat c d := by
  have e := red_gram m
  have f := red_gram n
  have t := congrArg red det
  rw [map_sub,map_mul,map_mul,red_two,sub_eq_zero] at t
  by_cases az : red a=0
  · have bz:=(agree_zero e).mp az
    have cn : red c ≠ 0 := by
      intro cz
      have dz:=(agree_zero f).mp cz
      obtain ⟨u,hu⟩:=(red_zero _).mp az
      obtain ⟨v,hv⟩:=(red_zero _).mp bz
      have r : u*d-v*c=1 := by
        apply mul_left_cancel₀ (two_nonzero : (2:R)≠0)
        rw [mul_sub,←mul_assoc,←mul_assoc,←hu,←hv,mul_one,det]
      have s:=congrArg red r
      rw [map_sub,map_mul,map_mul,cz,dz,mul_zero,mul_zero,sub_zero,map_one] at s
      exact zero_ne_one s
    refine ⟨⟨red c,red d,cn,(agree_zero f).not.mp cn,f⟩,?_,mul_comm _ _⟩
    change red c*red b=red d*red a
    rw [az,bz,mul_zero,mul_zero]
  · exact ⟨⟨red a,red b,az,(agree_zero e).not.mp az,e⟩,mul_comm _ _,t⟩

end
end GolayNeighbour
