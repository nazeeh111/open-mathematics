import Normalize

/-! At most two powers of two in a cleared rotation product.
The exponent in the Laurent ring is twice the original exponent minus
the span, so reflection in the two ends becomes Laurent inversion. -/
namespace ReflectionWord
open GolayDivision DyadicGolay DyadicGolay.Piece
noncomputable section
set_option maxHeartbeats 4500000
set_option Elab.async false

def row (P : Piece) : B := red P.a + red P.b
def opposite (P : Piece) : B := red (rev P.a) + red (rev P.b)
def col (P : Piece) : B := red P.a + red (rev P.b)
def otherCol (P : Piece) : B := red (rev P.a) + red P.b
def reflection (P : Piece) : B := row P + opposite P
def atMostTwo (P : Piece) : Prop :=
  ∃ x y : B, IsUnit x ∧ IsUnit y ∧ reflection P=x+y

lemma fromZero {P : Piece} (h : reflection P=0) : atMostTwo P :=
  ⟨1,1,isUnit_one,isUnit_one,h.trans (char_two 1).symm⟩

lemma fromCols (P : Piece) : reflection P = col P + otherCol P := by
  unfold reflection row opposite col otherCol
  ring

lemma halveZero {M X : Piece} (h : twice (block M) X) : reflection X=0 := by
  have f : (M*had).a-(M*had).b=2*X.a := by simpa [block] using h.1
  have g : (M*had).a+(M*had).b=2*X.b := by simpa [block] using h.2
  have u : X.a+X.b=(M*had).a := by
    apply scalar_cancel (n:=2) (by decide)
    rw [mul_add,Nat.cast_ofNat,←f,←g]
    ring
  have v : X.a-X.b= -(M*had).b := by
    apply scalar_cancel (n:=2) (by decide)
    rw [mul_sub,Nat.cast_ofNat,←f,←g]
    ring
  have er : row X=red (M*had).b := by
    unfold row
    rw [←red_sub,v,red_neg]
  have eg : opposite X=red (M*had).b := by
    unfold opposite
    rw [←red_add,←map_add,u]
    simp only [mul_a,mul_b,had_a,had_b,mul_one,map_sub,double_rev,red_sub,red_add]
    exact add_comm _ _
  unfold reflection
  rw [er,eg,char_two]

lemma unitCol {P : Piece} (zero : reflection P=0) (odd : P.wt%2=1) :
    IsUnit (col P) := by
  have same : col P=otherCol P := by
    rw [fromCols] at zero
    exact add_right_cancel (zero.trans (char_two _).symm)
  have n:=congrArg red P.norm
  rw [red_add,red_mul,red_mul,red_nat _ odd] at n
  suffices (row P)*(col P)=1 from isUnit_of_mul_eq_one_right _ _ this
  unfold row
  rw [add_mul]
  calc
    _ = red P.a * otherCol P + red P.b * col P := by rw [same]
    _ = (red P.a * red (rev P.a) + red P.b * red (rev P.b)) +
        (red P.a*red P.b + red P.a*red P.b) := by unfold otherCol col;ring
    _ = 1 := by rw [n,char_two,add_zero]

lemma onLeft {P : Piece} (Q : Piece) (zero : reflection P=0) :
    reflection (P*Q) = row P * reflection Q := by
  have same : opposite P=row P := by
    unfold reflection at zero
    exact (add_right_cancel (zero.trans (char_two _).symm)).symm
  calc
    _ = row P*(red Q.a + red (rev Q.b)) +
        opposite P*(red Q.b + red (rev Q.a)) := by
      simp only [reflection,row,opposite,mul_a,mul_b,map_sub,map_add,map_mul,
        double_rev,red_mul,red_add,red_sub]
      ring
    _ = _ := by rw [same];unfold reflection row opposite;ring

lemma onRight (P : Piece) {Q : Piece} (zero : reflection Q=0) :
    reflection (P*Q) = col Q * reflection P := by
  have same : otherCol Q=col Q := by
    rw [fromCols] at zero
    exact (add_right_cancel (zero.trans (char_two _).symm)).symm
  calc
    _ = col Q * row P + otherCol Q * opposite P := by
      simp only [reflection,row,opposite,col,otherCol,mul_a,mul_b,map_sub,map_add,map_mul,
        double_rev,red_mul,red_add,red_sub]
      ring
    _ = _ := by rw [same];unfold reflection;ring

lemma middle {P : Piece} (odd : P.wt%2=1)
    (mono : red P.a=0 ∨ red P.b=0) :
    IsUnit (row P) ∧ IsUnit (opposite P) := by
  have n:=congrArg red P.norm
  rw [red_add,red_mul,red_mul,red_nat _ odd] at n
  have h : row P * opposite P=1 := by
    unfold row opposite
    rcases mono with r|r
    · have f : red (rev P.a)=0 := by rw [red_rev (r.trans red_zero.symm),map_zero,red_zero]
      simpa only [r,f,zero_mul,zero_add] using n
    · have f : red (rev P.b)=0 := by rw [red_rev (r.trans red_zero.symm),map_zero,red_zero]
      simpa only [r,f,zero_mul,add_zero] using n
  exact ⟨isUnit_of_mul_eq_one_right _ _ ((mul_comm _ _).trans h),isUnit_of_mul_eq_one_right _ _ h⟩

lemma evenOfTwice {P Q : Piece} (h : twice P Q) : divisible P :=
  ⟨(red_dvd _).mpr ⟨_,h.1⟩,(red_dvd _).mpr ⟨_,h.2⟩⟩

def four (A M C : Piece) := block A * (M * block C)
def fourfold (P Q : Piece) : Prop :=
  P.a=2*(2*Q.a) ∧ P.b=2*(2*Q.b)

lemma even4 {P Q : Piece} (h : fourfold P Q) : divisible P :=
  ⟨(red_dvd _).mpr ⟨_,h.1⟩,(red_dvd _).mpr ⟨_,h.2⟩⟩

lemma cancel {P Q X : Piece} (h : fourfold P Q) (first : twice P X) :
    twice X Q :=
  ⟨scalar_cancel (n:=2) (by decide) (first.1.symm.trans h.1),
   scalar_cancel (n:=2) (by decide) (first.2.symm.trans h.2)⟩

theorem twoDivisions {A M C Q : Piece}
    (ao : A.wt%2=1) (mo : M.wt%2=1) (co : C.wt%2=1)
    (mono : red M.a=0 ∨ red M.b=0) (h : fourfold (four A M C) Q) :
    atMostTwo Q := by
  by_cases bm : divisible (block M)
  · obtain ⟨Y,_,hm⟩:=halve mo bm
    have step : twice (four A M C) (block (A*(Y*C))) := by
      have g:=times_left (times_left (times_right (times_right hm C) had) A) had
      unfold four block at *
      simp only [assoc] at g ⊢
      exact g
    exact fromZero (halveZero (cancel h step))
  have bc : divisible (block C) := by
    by_contra nc
    have ny : ¬divisible (had*(M*block C)) := by
      intro even
      have eq : had*(M*block C)=block M*(C*had) := by
        unfold block
        simp only [assoc]
      rw [eq] at even
      exact bm (block_even even nc)
    obtain ⟨X,x,l⟩:=halve ao (block_even (even4 h) ny)
    have e : divisible (X*(M*block C)) :=
      evenOfTwice (cancel h (times_right l (M*block C)))
    exact nc (pull mo (pull x.1 e))
  obtain ⟨Z,z,r⟩:=halve co bc
  have rest : twice (block A*(M*Z)) Q :=
    cancel h (times_left (times_left r M) (block A))
  have odd : (M*Z).wt%2=1 := by rw [mul_wt,Nat.mul_mod,mo,z.1]
  have ba : divisible (block A) :=
    block_even (evenOfTwice rest) (fun hd => had_even hd odd)
  obtain ⟨X,x,l⟩:=halve ao ba
  have f:=times_right l (M*Z)
  have xa : Q.a=(X*(M*Z)).a := scalar_cancel (n:=2) (by decide) (rest.1.symm.trans f.1)
  have xb : Q.b=(X*(M*Z)).b := scalar_cancel (n:=2) (by decide) (rest.2.symm.trans f.2)
  have u : IsUnit (row X) := by simpa only [row,red_add] using x.2
  have zc:=unitCol (halveZero r) z.1
  have v:=middle mo mono
  refine ⟨row X*(col Z*row M),row X*(col Z*opposite M),
          u.mul (zc.mul v.1),u.mul (zc.mul v.2),?_⟩
  calc
    reflection Q = reflection (X*(M*Z)) := by unfold reflection row opposite; rw [xa,xb]
    _ = _ := by
      rw [onLeft _ (halveZero l),onRight _ (halveZero r)]
      unfold reflection
      ring

#print axioms halveZero
#print axioms twoDivisions
end
end ReflectionWord
