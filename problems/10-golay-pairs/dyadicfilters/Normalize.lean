import ParityLaurent
import Columns

/-! Removing a scalar factor two from a product over the integer
Laurent ring. The result is another product, of unspecified length. -/
namespace DyadicGolay
open GolayDivision Piece
noncomputable section
set_option maxHeartbeats 4500000
set_option Elab.async false

def divisible (X : Piece) := red X.a=0 ∧ red X.b=0
def ordinary (X : Piece) := X.wt%2=1 ∧ IsUnit (red (X.a+X.b))
inductive Word : Piece → Prop where
  | nil : Word 1
  | cons {P Q : Piece} : P=had ∨ ordinary P → Word Q → Word (P*Q)

lemma join {P Q : Piece} (x : Word P) (y : Word Q) : Word (P*Q) := by
  induction x with
  | nil => rwa [unit_mul]
  | cons side _ ih => rw [assoc]; exact Word.cons side ih

lemma first_had {P : Piece} (x : Word P) :
    P.wt%2=1 ∨ ∃ M T, Word M ∧ M.wt%2=1 ∧ Word T ∧ P=M*(had*T) := by
  induction x with
  | nil => exact Or.inl rfl
  | @cons A X side rest ih =>
    rcases side with h|h
    · exact Or.inr ⟨1,X,Word.nil,rfl,rest,by rw [h,unit_mul]⟩
    rcases ih with odd|⟨M,T,y,m,t,e⟩
    · left; rw [mul_wt,Nat.mul_mod,h.1,odd]
    · right
      refine ⟨A*M,T,Word.cons (Or.inr h) y,?_,t,?_⟩
      · rw [mul_wt,Nat.mul_mod,h.1,m]
      · rw [e,assoc]

lemma pull {P X : Piece} (odd : P.wt%2=1) (e : divisible (P*X)) :
    divisible X := by
  have l : rev P.a*(P*X).a+rev P.b*(P*X).b=(P.wt:R)*X.a := by
    rw [mul_a,mul_b,←P.norm];ring
  have r : P.a*(P*X).b-P.b*(P*X).a=(P.wt:R)*X.b := by
    rw [mul_a,mul_b,←P.norm];ring
  have u:=congrArg red l
  have v:=congrArg red r
  simp only [red_add,red_sub,red_mul,e.1,e.2,mul_zero,add_zero,red_nat _ odd,one_mul] at u v
  exact ⟨u.symm,v.symm⟩

lemma push {P X : Piece} (e : divisible X) : divisible (P*X) := by
  unfold divisible
  simp only [mul_a,mul_b,red_add,red_sub,red_mul,e.1,e.2,mul_zero,add_zero,and_self]

lemma had_test {P : Piece} : divisible (had*P) ↔ red P.a+red P.b=0 := by
  unfold divisible
  simp [char_two]

lemma had_even {P : Piece} (e : divisible (had*P)) : P.wt%2≠1 := by
  intro odd
  have h:=had_test.mp e
  have eq : red P.a=red P.b := add_right_cancel (h.trans (char_two _).symm)
  have n:=congrArg red P.norm
  rw [red_add,red_mul,red_mul,red_nat _ odd,eq,red_rev eq,char_two] at n
  exact zero_ne_one n

def block (M : Piece) := had*(M*had)

lemma symmetric (M : Piece) :
    red (block M).a=red (block M).b ∧ red (rev (block M).b)=red (block M).a := by
  unfold block
  simp only [mul_a,mul_b,had_a,had_b,map_one,map_mul,map_add,map_sub,
    double_rev,one_mul,mul_one,red_sub,red_add]
  constructor <;> ring

lemma block_even {M T : Piece} (e : divisible (block M*T))
    (nz : ¬divisible (had*T)) : divisible (block M) := by
  have h:=e.1
  rw [mul_a,red_sub,red_mul,red_mul,(symmetric M).2,←mul_add] at h
  rcases mul_eq_zero.mp h with v|v
  · exact ⟨v,(symmetric M).1.symm.trans v⟩
  · exact (nz (had_test.mpr v)).elim

theorem halve {M : Piece} (odd : M.wt%2=1) (e : divisible (block M)) :
    ∃ Y, ordinary Y ∧ twice (block M) Y := by
  obtain ⟨a,ha⟩:=(red_dvd _).mp e.1
  obtain ⟨b,hb⟩:=(red_dvd _).mp e.2
  have norm : a*rev a+b*rev b=(M.wt:R) := by
    have n:=(block M).norm
    have z : (block M).wt=2*(M.wt*2) := rfl
    rw [ha,hb,z,map_mul,map_mul,map_ofNat,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at n
    apply scalar_cancel (n:=4) (by decide)
    push_cast
    convert n using 1 <;> ring
  refine ⟨⟨a,b,M.wt,M.pos,norm⟩,⟨odd,?_⟩,ha,hb⟩
  change IsUnit (red (a+b))
  have f : (M*had).a-(M*had).b=2*a := by simpa [block] using ha
  have g : (M*had).a+(M*had).b=2*b := by simpa [block] using hb
  have u : a+b=(M*had).a := by
    apply scalar_cancel (n:=2) (by decide)
    rw [mul_add,Nat.cast_ofNat,←f,←g]
    ring
  have v : red (M*had).a=red (M*had).b := by
    have p:=had_test.mp (show divisible (had*(M*had)) from e)
    exact add_right_cancel (p.trans (char_two _).symm)
  have w : rev M.a*(M*had).a+rev M.b*(M*had).b=(M.wt:R) := by
    rw [←M.norm]
    simp only [mul_a,mul_b,had_a,had_b,mul_one]
    ring
  have t:=congrArg red w
  rw [red_add,red_mul,red_mul,red_nat _ odd,←v,←add_mul] at t
  rw [u]
  exact isUnit_of_mul_eq_one_right _ _ t

theorem contraction {P : Piece} (word : Word P) (e : divisible P) :
    ∃ Q, Word Q ∧ twice P Q := by
  induction word with
  | nil =>
    have h:=e.1
    rw [one_a,red_one] at h
    exact (one_ne_zero h).elim
  | @cons A X side rest ih =>
    rcases side with rfl|o
    · by_cases d : divisible X
      · obtain ⟨q,w,h⟩:=ih d
        exact ⟨had*q,Word.cons (Or.inl rfl) w,times_left h had⟩
      obtain ⟨M,T,_,odd,t,rfl⟩:=(first_had rest).resolve_left (had_even e)
      have nz : ¬divisible (had*T) := fun h => d (push h)
      have p : had*(M*(had*T))=block M*T := by unfold block;rw [assoc,assoc]
      rw [p] at e ⊢
      obtain ⟨Y,y,h⟩:=halve odd (block_even e nz)
      exact ⟨Y*T,Word.cons (Or.inr y) t,times_right h T⟩
    · obtain ⟨q,w,h⟩:=ih (pull o.1 e)
      exact ⟨A*q,Word.cons (Or.inr o) w,times_left h A⟩

def shape (w : ℕ) := ∃ a b : ℕ, w=2^a*5^b

theorem integral {P : Piece} (word : Word P) (out : P.signed) : shape P.wt := by
  induction word with
  | nil => exact ⟨0,0,rfl⟩
  | @cons A X side _ ih =>
    obtain ⟨t,s⟩:=factors out
    obtain ⟨a,b,h⟩:=ih s
    rw [mul_wt,h]
    rcases side with rfl|o
    · exact ⟨a+1,b,by rw [had_wt,pow_succ];ring⟩
    rcases site t.1 t.2 A.norm o.2 with r|r
    · exact ⟨a,b,by rw [r,one_mul]⟩
    · exact ⟨a,b+1,by rw [r,pow_succ];ring⟩

theorem normalized (r : ℕ) {P Q : Piece} (word : Word P) (out : Q.signed)
    (a : P.a=2^r*Q.a) (b : P.b=2^r*Q.b) : shape Q.wt := by
  induction r generalizing P with
  | zero =>
    simp only [pow_zero,one_mul] at a b
    have eq : P=Q := by
      refine Piece.ext a b ?_
      have h:=P.energy_eq
      rw [a,b,Q.energy_eq] at h
      omega
    exact integral (eq ▸ word) out
  | succ r ih =>
    rw [pow_succ',mul_assoc] at a b
    have e : divisible P :=
      ⟨(red_dvd _).mpr ⟨_,a⟩,(red_dvd _).mpr ⟨_,b⟩⟩
    obtain ⟨Y,w,d⟩:=contraction word e
    exact ih w (scalar_cancel (n:=2) (by decide) (d.1.symm.trans a))
      (scalar_cancel (n:=2) (by decide) (d.2.symm.trans b))

#print axioms halve
#print axioms contraction
#print axioms normalized
end
end DyadicGolay
