import Parity

/-! Short vectors for a determinant congruence. A Frame consists of
the original finite binary rows and their lag equations, and an odd
divisor greater than one of their length. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section

structure Frame where
  n : ℕ
  d : ℕ
  hn : 0<n
  hd : 1<d
  odd : d%2=1
  factor : d ∣ n
  x : Golay.Row
  y : Golay.Row
  bx : Golay.binary n x
  byn : Golay.binary n y
  hc : Golay.complementary n x y

abbrev Frame.X (f : Frame) := word f.n f.x
abbrev Frame.Y (f : Frame) := word f.n f.y

def mass (a b : R) : ℤ := energy a+energy b
def gram (a b : R) := a*rev a+b*rev b

lemma gram_zero (a b : R) : gram a b 0=mass a b := rfl

lemma rev_gram (a b : R) : rev (gram a b)=gram a b := by
  simp only [gram,map_mul,map_add,double_rev]
  ring

lemma mass_parity (a b : R) : mass a b % 2=(total a+total b)%2 := by
  have p:=total_parity a
  have q:=total_parity b
  unfold mass
  omega

lemma energy_nonneg (a : R) : 0 ≤ energy a := by
  have := card_energy a
  omega

lemma mass_nonneg (a b : R) : 0 ≤ mass a b :=
  add_nonneg (energy_nonneg _) (energy_nonneg _)

def good (f : Frame) (a b : R) : Prop := (f.d:R) ∣ f.X*b-f.Y*a

structure project (f : Frame) (a b p q : R) : Prop where
  first : rev f.X*a+rev f.Y*b=(f.d:R)*p
  second : f.X*b-f.Y*a=(f.d:R)*q

namespace Frame

variable (f : Frame)
lemma norm : gram f.X f.Y=((2*f.n:ℕ):R) := gram_word f.bx f.byn f.hc
lemma lead : starter f.X := word_starter f.hn f.bx
lemma divisor : (f.d:R) ∣ ((2*f.n:ℕ):R) := by
  obtain ⟨k,hk⟩:=dvd_mul_of_dvd_right f.factor 2
  exact ⟨(k:R),by rw [hk,Nat.cast_mul]⟩
lemma positive : (0:ℤ)<f.d := by have:=f.hd;omega

end Frame

variable {f : Frame} {a b c e p q : R}

theorem project_exists (h : good f a b) : ∃ p q, project f a b p q := by
  have dvd : (f.d:R) ∣ rev f.X*a+rev f.Y*b := by
    apply cancel_head f.lead
    rw [show f.X*(rev f.X*a+rev f.Y*b) =
      gram f.X f.Y*a+(f.X*b-f.Y*a)*rev f.Y by unfold gram;ring,f.norm]
    exact dvd_add (dvd_mul_of_dvd_left f.divisor _) (dvd_mul_of_dvd_left h _)
  obtain ⟨p,hp⟩:=dvd
  obtain ⟨q,hq⟩:=h
  exact ⟨p,q,hp,hq⟩

lemma project.good (t : project f a b p q) : good f a b := ⟨q,t.second⟩

lemma dot_dvd (h : good f a b) : (f.d:R) ∣ rev a*f.X+rev b*f.Y := by
  obtain ⟨p,q,t⟩:=project_exists h
  refine ⟨rev p,?_⟩
  have e:=congrArg (fun v : R => rev v) t.first
  simp only [map_add,map_mul,double_rev,map_natCast] at e
  rw [←e];ring

lemma gram_dvd (h : good f a b) (k : good f c e) :
    (f.d:R) ∣ rev a*c+rev b*e := by
  apply cancel_head f.lead
  rw [show f.X*(rev a*c+rev b*e)=(rev a*f.X+rev b*f.Y)*c+rev b*(f.X*e-f.Y*c) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (dot_dvd h) _) (dvd_mul_of_dvd_right k _)

lemma cross_dvd (h : good f a b) (k : good f c e) :
    (f.d:R) ∣ a*e-b*c := by
  apply cancel_head f.lead
  rw [show f.X*(a*e-b*c)=a*(f.X*e-f.Y*c)-(f.X*b-f.Y*a)*c by ring]
  exact dvd_sub (dvd_mul_of_dvd_right k _) (dvd_mul_of_dvd_left h _)

lemma norm_dvd (h : good f a b) : (f.d:R) ∣ gram a b := by
  unfold gram; rw [mul_comm a,mul_comm b];exact gram_dvd h h

theorem mass_dvd (h : good f a b) : (f.d:ℤ) ∣ mass a b :=
  (dvd_iff f.d _).mp (norm_dvd h) 0

lemma project.inverse (t : project f a b p q) :
    ((2*f.n:ℕ):R)*a=(f.d:R)*(f.X*p-rev f.Y*q) ∧
    ((2*f.n:ℕ):R)*b=(f.d:R)*(f.Y*p+rev f.X*q) := by
  rw [mul_sub (f.d:R),mul_add (f.d:R),mul_left_comm (f.d:R) f.X,
      mul_left_comm (f.d:R) f.Y,mul_left_comm (f.d:R) (rev f.X),
      mul_left_comm (f.d:R) (rev f.Y),←t.first,←t.second,←f.norm]
  unfold gram;constructor <;> ring

lemma project.mass_eq (t : project f a b p q) :
    (f.d:ℤ)^2*mass p q=2*f.n*mass a b := by
  have z : (f.d:R)*((f.d:R)*gram p q)=
      gram ((f.d:R)*p) ((f.d:R)*q) := by
    simp only [gram,map_mul,map_natCast]; ring
  rw [←t.first,←t.second,
    show gram (rev f.X*a+rev f.Y*b) (f.X*b-f.Y*a) =
      gram f.X f.Y*gram a b by simp only [gram,map_add,map_mul,map_sub,double_rev];ring,
    f.norm] at z
  have v:=congrArg (fun c : R => c 0) z
  dsimp only at v
  rw [scalar,scalar,scalar,gram_zero,gram_zero,Nat.cast_mul,Nat.cast_ofNat] at v
  rw [sq,mul_assoc];exact v

theorem project.residues (t : project f a b p q) (odd : mass a b%2=1) :
    balanced f.n p ∧ balanced f.n q := by
  rw [mass_parity] at odd
  have hd : (f.d:ℤ)%2=1 := by have:=f.odd; omega
  constructor
  · intro r
    have v:=congrArg (residue f.n (r%(f.n:ℤ))) t.first
    rw [map_add, residue_scalar] at v
    have lhs := congrArg (fun u : ℤ => u%2) v
    dsimp only at lhs
    rw [Int.mul_emod,hd,one_mul,Int.emod_emod] at lhs
    have x:=residue_product (rev_balanced (word_balanced f.hn f.bx)) a r
    have y:=residue_product (rev_balanced (word_balanced f.hn f.byn)) b r
    unfold Frame.X Frame.Y at lhs
    omega
  · intro r
    have v:=congrArg (residue f.n (r%(f.n:ℤ))) t.second
    rw [map_sub, residue_scalar] at v
    have lhs := congrArg (fun u : ℤ => u%2) v
    dsimp only at lhs
    rw [Int.mul_emod,hd,one_mul,Int.emod_emod] at lhs
    have x:=residue_product (word_balanced f.hn f.bx) b r
    have y:=residue_product (word_balanced f.hn f.byn) a r
    unfold Frame.X Frame.Y at lhs
    omega

theorem odd_mass (h : good f a b) (odd : mass a b%2=1) :
    (f.d:ℤ)^2≤mass a b := by
  obtain ⟨p,q,t⟩:=project_exists h
  obtain ⟨bp,bq⟩:=t.residues odd
  have low : (2:ℤ)*f.n≤mass p q := by
    unfold mass
    have u:=many p bp
    have v:=many q bq
    have r:=card_energy p
    have s:=card_energy q
    omega
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2*f.n by have:=f.hn;omega)
  rw [← t.mass_eq,mul_comm _ ((f.d:ℤ)^2)]
  exact mul_le_mul_of_nonneg_left low (sq_nonneg _)

theorem project.minimal (t : project f a b p q) (m : mass a b=(f.d:ℤ)^2) :
    ternary p ∧ ternary q := by
  have odd : mass a b%2=1 := by
    rw [m,sq, Int.mul_emod,show (f.d:ℤ)%2=1 by have:=f.odd;omega]
    decide
  obtain ⟨bp,bq⟩:=t.residues odd
  have u:=many p bp
  have v:=many q bq
  have r:=card_energy p
  have s:=card_energy q
  have yes : mass p q=2*f.n := by
    apply mul_left_cancel₀ (show (f.d:ℤ)^2≠0 from ne_of_gt (pow_pos f.positive 2))
    rw [t.mass_eq,m,mul_comm]
  unfold mass at yes
  exact ⟨sign_energy (by omega),sign_energy (by omega)⟩

#print axioms odd_mass
#print axioms project.minimal
end
end GolayShort
