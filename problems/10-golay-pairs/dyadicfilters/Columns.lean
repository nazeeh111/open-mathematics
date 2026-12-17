import IntegralSupport

/-! Products of integral Laurent columns of positive constant norm.
An equality in the term count forces ternarity in each factor. -/
namespace DyadicGolay
open GolayDivision Finset
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 3500000
set_option Elab.async false

structure Piece where
  a : R
  b : R
  wt : ℕ
  pos : 0 < wt
  norm : a * rev a + b * rev b = (wt:R)

namespace Piece

@[ext] theorem ext {P Q : Piece} (first : P.a=Q.a) (second : P.b=Q.b)
    (weight : P.wt=Q.wt) : P=Q := by
  cases P
  cases Q
  simp only at first second weight
  subst_vars
  rfl

instance : One Piece := ⟨⟨1,0,1,by decide,by simp⟩⟩

def had : Piece := ⟨1,1,2,by decide,by simp [one_add_one_eq_two]⟩

instance : Mul Piece := ⟨fun P Q =>
  ⟨model P.a P.b Q.a Q.b,mate P.a P.b Q.a Q.b,P.wt*Q.wt,
    Nat.mul_pos P.pos Q.pos,by rw [normProduct,P.norm,Q.norm,Nat.cast_mul]⟩⟩

@[simp] theorem mul_a (P Q : Piece) : (P*Q).a=P.a*Q.a-rev P.b*Q.b := rfl
@[simp] theorem mul_b (P Q : Piece) : (P*Q).b=P.b*Q.a+rev P.a*Q.b := rfl
@[simp] theorem mul_wt (P Q : Piece) : (P*Q).wt=P.wt*Q.wt := rfl
@[simp] theorem one_a : (1:Piece).a=1 := rfl
@[simp] theorem one_b : (1:Piece).b=0 := rfl
@[simp] theorem one_wt : (1:Piece).wt=1 := rfl
@[simp] theorem had_a : had.a=1 := rfl
@[simp] theorem had_b : had.b=1 := rfl
@[simp] theorem had_wt : had.wt=2 := rfl

theorem assoc (P Q S : Piece) : P*Q*S=P*(Q*S) := by
  apply ext
  · simp only [mul_a,mul_b,map_add,map_mul,map_sub,double_rev]
    ring
  · simp only [mul_a,mul_b,map_add,map_mul,map_sub,double_rev]
    ring
  · simp only [mul_wt,Nat.mul_assoc]

theorem unit_mul (P : Piece) : 1*P=P := by apply ext <;> simp
theorem mul_unit (P : Piece) : P*1=P := by apply ext <;> simp

def signed (P : Piece) := ternary P.a ∧ ternary P.b
def sites (P : Piece) := P.a.support.card+P.b.support.card

lemma energy_eq (P : Piece) : energy P.a+energy P.b=(P.wt:ℤ) := by
  have h:=congrArg (fun a : R => a 0) P.norm
  change energy P.a+energy P.b=(P.wt:R) 0 at h
  rw [AddMonoidAlgebra.natCast_def] at h
  exact h.trans Finsupp.single_eq_same

theorem bound (P : Piece) : P.sites≤P.wt := by
  have e:=P.energy_eq
  have f:=card_energy P.a
  have g:=card_energy P.b
  unfold sites
  omega

theorem full (P : Piece) : P.signed ↔ P.sites=P.wt := by
  have h:=P.energy_eq
  unfold sites signed
  constructor
  · rintro ⟨p,q⟩
    rw [energy_sign p,energy_sign q] at h
    omega
  · intro h'
    have :=card_energy P.a
    have :=card_energy P.b
    exact ⟨sign_energy (by omega),sign_energy (by omega)⟩

private lemma rc (x : R) : (rev x).support.card=x.support.card := by
  have h : (rev x).support = -x.support := by ext k; simp
  rw [h]
  simp

lemma raw (P Q : Piece) : (P*Q).sites≤P.sites*Q.sites := by
  have f : (P*Q).a.support ⊆ (P.a.support+Q.a.support) ∪
      ((rev P.b).support+Q.b.support) :=
    Finsupp.support_sub.trans (Finset.union_subset_union
      (AddMonoidAlgebra.support_mul ..) (AddMonoidAlgebra.support_mul ..))
  have g : (P*Q).b.support ⊆ (P.b.support+Q.a.support) ∪
      ((rev P.a).support+Q.b.support) :=
    Finsupp.support_add.trans (Finset.union_subset_union
      (AddMonoidAlgebra.support_mul ..) (AddMonoidAlgebra.support_mul ..))
  have est (x y z w : R) :
      ((x.support+y.support) ∪ ((rev z).support+w.support)).card ≤
      x.support.card*y.support.card+z.support.card*w.support.card := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add Finset.card_add_le
    simpa only [rc] using @Finset.card_add_le ℤ _ _ (rev z).support w.support
  have p:=(card_le_card f).trans (est ..)
  have q:=(card_le_card g).trans (est ..)
  unfold sites
  nlinarith

theorem factors {P Q : Piece} (sig : (P*Q).signed) : P.signed ∧ Q.signed := by
  have h:=(P*Q).full.mp sig
  have a:=P.bound
  have b:=Q.bound
  have e:=P.raw Q
  rw [h,mul_wt] at e
  rw [P.full,Q.full]
  have i:=P.pos
  have j:=Q.pos
  constructor
  · by_contra d
    have e':=Nat.mul_le_mul_left P.sites b
    exact (Nat.not_lt_of_ge (e.trans e')) (Nat.mul_lt_mul_of_pos_right (by omega) j)
  · by_contra d
    have e':=Nat.mul_le_mul_right Q.sites a
    exact (Nat.not_lt_of_ge (e.trans e')) (Nat.mul_lt_mul_of_pos_left (by omega) i)

/-- X is twice Y, coefficient by coefficient. -/
def twice (X Y : Piece) := X.a=2*Y.a ∧ X.b=2*Y.b
lemma times_left {X Y : Piece} (h : twice X Y) (P : Piece) : twice (P*X) (P*Y) := by
  unfold twice
  simp only [mul_a,mul_b,h.1,h.2]
  constructor <;> ring

lemma times_right {X Y : Piece} (h : twice X Y) (P : Piece) : twice (X*P) (Y*P) := by
  unfold twice
  simp only [mul_a,mul_b,h.1,h.2,map_mul,map_ofNat]
  constructor <;> ring

#print axioms factors
end Piece
end
end DyadicGolay
