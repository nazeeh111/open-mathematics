import BinaryInput
import Energy

/-! Splitting the determinant congruence into residue classes, with
different origins for the two components. All polynomials are ordinary
integral Laurent polynomials, with no reduction of the lag variable. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

variable {d e : ℕ} {h r s : ℤ} {P Q a b : R}

def oneClass (h r : ℤ) (p : R) : Prop := ∀ i ∈ p.support, h ∣ i-r

def partOf (h r : ℤ) (p : R) : R :=
  Finsupp.filter (fun i : ℤ => h ∣ i-r) p

lemma at_part (p : R) (i : ℤ) :
    partOf h r p i = if h ∣ i-r then p i else 0 :=
  Finsupp.filter_apply _ _ _

lemma mult (hp : oneClass h r P) (a : R) (i j : ℤ) :
    (P * partOf h j a) i =
      if h ∣ i-(r+j) then (P*a) i else 0 := by
  rw [mulCoeff,mulCoeff,Finsupp.sum,Finsupp.sum]
  by_cases v : h ∣ i-(r+j)
  · rw [if_pos v]
    apply sum_congr rfl
    intro k hk
    have z : h ∣ (i-k)-j := by
      rw [show i-k-j=(i-(r+j))-(k-r) by ring]
      exact dvd_sub v (hp k hk)
    rw [at_part,if_pos z]
  · rw [if_neg v]
    apply sum_eq_zero
    intro k hk
    have z : ¬h ∣ (i-k)-j := by
      intro a
      apply v
      rw [show i-(r+j)=(i-k-j)+(k-r) by ring]
      exact dvd_add a (hp k hk)
    rw [at_part,if_neg z,mul_zero]

theorem restrict (hp : oneClass h 0 P) (hq : oneClass h s Q)
    (rel : GolayDual.congr d P Q a b) (j : ℤ) :
    GolayDual.congr d P Q (partOf h j a) (partOf h (s+j) b) := by
  unfold GolayDual.congr at *
  rw [dvd_iff] at rel ⊢
  intro i
  change (d:ℤ) ∣ (P*partOf h (s+j) b) i - (Q*partOf h j a) i
  rw [mult hp,mult hq,zero_add]
  split
  · exact rel i
  · simp

theorem transfer (G : Data d e) (start : starter P)
    (dir : GolayDual.congr d G.C G.E P Q) :
    GolayDual.congr d G.C G.E a b ↔ GolayDual.congr d P Q a b := by
  constructor
  · intro rel
    apply cancel_head (show starter (G.C+G.E) from G.lead)
    rw [show (G.C+G.E)*(P*b-Q*a)=(G.C*b-G.E*a)*(P+Q)-
             (G.C*Q-G.E*P)*(a+b) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left rel _) (dvd_mul_of_dvd_left dir _)
  · intro rel
    apply cancel_head start
    rw [show P*(G.C*b-G.E*a)=G.C*(P*b-Q*a)+(G.C*Q-G.E*P)*a by ring]
    exact dvd_add (dvd_mul_of_dvd_right rel _) (dvd_mul_of_dvd_left dir _)

theorem projected (G : Data d e) (start : starter P)
    (hp : oneClass h 0 P) (hq : oneClass h s Q)
    (dir : GolayDual.congr d G.C G.E P Q)
    (rel : GolayDual.congr d G.C G.E a b) (j : ℤ) :
    GolayDual.congr d G.C G.E (partOf h j a) (partOf h (s+j) b) :=
  (transfer G start dir).2 (restrict hp hq ((transfer G start dir).1 rel) j)

lemma cross_zero (a b : R) (z : ∀ i, a i=0 ∨ b i=0) :
    (a*rev b) 0=0 := by
  rw [mulCoeff,Finsupp.sum]
  apply sum_eq_zero
  intro i _
  rw [rev_apply,zero_sub,neg_neg]
  rcases z i with l|l <;> simp [l]

lemma split_energy (a : R) (h j : ℤ) :
    energy (partOf h j a)+energy (a-partOf h j a)=energy a := by
  let p:=partOf h j a
  have z (i : ℤ) : p i = 0 ∨ (a-p) i=0 := by
    change partOf h j a i = 0 ∨ a i - partOf h j a i=0
    rw [at_part];split <;> simp
  have v : a*rev a=p*rev p+(a-p)*rev (a-p)+p*rev (a-p)+(a-p)*rev p := by
    rw [map_sub];ring
  change (p*rev p) 0 + ((a-p)*rev (a-p)) 0=(a*rev a) 0
  rw [v]
  change _= (p*rev p) 0 + ((a-p)*rev (a-p)) 0 + (p*rev (a-p)) 0 + ((a-p)*rev p) 0
  rw [cross_zero p (a-p) z,cross_zero (a-p) p (fun i => (z i).symm),add_zero,add_zero]

lemma seed (G : Data d e) : GolayDual.congr d G.C G.E G.a G.b := by
  refine ⟨(e:R)*G.t,?_⟩
  rw [←mul_assoc (d:R),←G.g]
  unfold Data.C Data.E gram;ring

lemma seed_mass (G : Data d e) : mass G.a G.b=(d:ℤ)*(e:ℤ) := by
  rw [←gram_zero,G.g,scalar,AddMonoidAlgebra.natCast_def,
      AddMonoidAlgebra.single_apply,if_pos rfl]

lemma zero_mass (q : mass a b=0) : a=0 ∧ b=0 := by
  have l:=card_energy a
  have r':=card_energy b
  unfold mass at q
  have z : a.support.card=0 ∧ b.support.card=0 := by omega
  exact ⟨Finsupp.support_eq_empty.mp (card_eq_zero.mp z.1),
    Finsupp.support_eq_empty.mp (card_eq_zero.mp z.2)⟩

def concentrated (h s : ℤ) (a b : R) :=
  ∃ j, oneClass h j a ∧ oneClass h (s+j) b

lemma dichotomy (G : Data d e) (start : starter P)
    (hp : oneClass h 0 P) (hq : oneClass h s Q)
    (dir : GolayDual.congr d G.C G.E P Q) :
    concentrated h s G.a G.b ∨
      ∃ u v, GolayDual.congr d G.C G.E u v ∧
        0 < mass u v ∧ 2*mass u v ≤ (d:ℤ)*(e:ℤ) := by
  let j : ℤ := if G.a 0=0 then -s else 0
  let u:=partOf h j G.a
  let v:=partOf h (s+j) G.b
  have rel : GolayDual.congr d G.C G.E u v :=
    projected G start hp hq dir (seed G) j
  have rest : GolayDual.congr d G.C G.E (G.a-u) (G.b-v) := by
    unfold GolayDual.congr
    rw [show G.C*(G.b-v)-G.E*(G.a-u)=
        (G.C*G.b-G.E*G.a)-(G.C*v-G.E*u) by ring]
    exact dvd_sub (seed G) rel
  have pos : 0 < mass u v := by
    have l:=mass_nonneg u v
    by_contra! bad
    obtain ⟨e₁,e₂⟩:=zero_mass (show mass u v=0 by omega)
    have a₀ : partOf h j G.a 0=0 := by exact congrArg (fun a : R => a 0) e₁
    have b₀ : partOf h (s+j) G.b 0=0 := by exact congrArg (fun a : R => a 0) e₂
    have unit : G.a 0+G.b 0=1 ∨ G.a 0+G.b 0= -1:=G.fst.1
    by_cases ha : G.a 0=0
    · simp [j,ha,at_part] at b₀
      omega
    · simp [j,ha,at_part] at a₀
  have exactSum : mass u v+mass (G.a-u) (G.b-v)=(d:ℤ)*(e:ℤ) := by
    have r₁:=split_energy G.a h j
    have r₂:=split_energy G.b h (s+j)
    rw [←seed_mass G]
    unfold mass u v
    omega
  rcases eq_or_lt_of_le (mass_nonneg (G.a-u) (G.b-v)) with z|z
  · left
    obtain ⟨aa,bb⟩:=zero_mass z.symm
    refine ⟨j,?_,?_⟩
    · intro i hi
      by_contra no
      have a' : G.a i=partOf h j G.a i := congrArg (fun a : R => a i) (sub_eq_zero.mp aa)
      rw [at_part,if_neg no] at a'
      exact Finsupp.mem_support_iff.mp hi a'
    · intro i hi
      by_contra no
      have b' : G.b i=partOf h (s+j) G.b i := congrArg (fun a : R => a i) (sub_eq_zero.mp bb)
      rw [at_part,if_neg no] at b'
      exact Finsupp.mem_support_iff.mp hi b'
  · right
    rcases le_total (mass u v) (mass (G.a-u) (G.b-v)) with w|w
    · exact ⟨u,v,rel,pos,by omega⟩
    · exact ⟨G.a-u,G.b-v,rest,z,by omega⟩

#print axioms projected
#print axioms dichotomy
end
end GolaySpacing
