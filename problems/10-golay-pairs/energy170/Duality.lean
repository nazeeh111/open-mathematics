import Orbit

/-! The two integral determinant congruences at complementary
divisors. The coordinate map is recorded by polynomial equations,
not by division in the Laurent ring. -/
namespace GolayDual
open GolayDivision GolayShort Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

def congr (d : ℕ) (C E c h : R) := (d:R) ∣ C*h-E*c

lemma odd_cancel {d : ℕ} (o : d%2=1) {x : R} (h : (d:R) ∣ 2*x) : (d:R) ∣ x := by
  rw [dvd_iff] at h ⊢
  intro i
  obtain ⟨k,hk⟩:=h i
  change (((2:ℕ):R)*x) i=(d:ℤ)*k at hk
  rw [scalar] at hk
  have e : (2*x i)%2=((d:ℤ)*k)%2 := by exact congrArg (fun j : ℤ => j%2) hk
  rw [Int.mul_emod (d:ℤ),show (d:ℤ)%2=1 by omega] at e
  obtain ⟨v,hv⟩:=Int.dvd_of_emod_eq_zero (show k%2=0 by omega)
  exact ⟨v,by rw [hv,Nat.cast_ofNat] at hk; nlinarith⟩

structure Data (d e : ℕ) where
  pd : 0<d
  pe : 0<e
  a : R
  b : R
  t : R
  unit : t*rev t=1
  g : gram a b=(d:R)*(e:R)
  fst : starter (a+b)
  lead : starter (a+rev b*t+(b-rev a*t))

namespace Data

variable {d e : ℕ} (G : Data d e)

def C := G.a+rev G.b*G.t
def E := G.b-rev G.a*G.t
def U := G.a+G.b
def V := G.a-G.b
def D := G.t*rev G.V
def J := -G.U

def relation (c h x y : R) :=
  rev G.a*c+rev G.b*h=(d:R)*x ∧ G.a*h-G.b*c=(d:R)*y

lemma inverse {c h x y : R} (r : G.relation c h x y) :
    model G.a G.b x y=(e:R)*c ∧ mate G.a G.b x y=(e:R)*h := by
  constructor
  · apply scalar_cancel G.pd
    unfold model
    rw [mul_sub,mul_left_comm _ G.a,mul_left_comm _ (rev G.b),←r.1,←r.2,
      ←mul_assoc,←G.g]
    unfold gram;ring
  · apply scalar_cancel G.pd
    unfold mate
    rw [mul_add,mul_left_comm _ G.b,mul_left_comm _ (rev G.a),←r.1,←r.2,
      ←mul_assoc,←G.g]
    unfold gram;ring

lemma forward {c h x y : R} (r : model G.a G.b x y=(e:R)*c)
    (s : mate G.a G.b x y=(e:R)*h) : G.relation c h x y := by
  constructor
  · apply scalar_cancel G.pe
    rw [mul_add,mul_left_comm _ (rev G.a),mul_left_comm _ (rev G.b),←r,←s,
      mul_left_comm (e:R) (d:R),←mul_assoc,←G.g]
    unfold gram model mate;ring
  · apply scalar_cancel G.pe
    rw [mul_sub,mul_left_comm _ G.a,mul_left_comm _ G.b,←r,←s,
      mul_left_comm (e:R) (d:R),←mul_assoc,←G.g]
    unfold gram model mate;ring

theorem first_side (c h : R) :
    congr d G.C G.E c h ↔ ∃ x y, G.relation c h x y := by
  have p : (d:R) ∣ G.C*G.b-G.E*G.a := by
    refine ⟨(e:R)*G.t,?_⟩
    rw [←mul_assoc (d:R),←G.g]
    unfold gram C E;ring
  have q : (d:R) ∣ G.C*rev G.a-G.E*(-rev G.b) := by
    refine ⟨(e:R),?_⟩
    rw [←G.g]
    unfold gram C E;ring
  constructor
  · intro r
    have both {a b : R} (u : (d:R) ∣ G.C*b-G.E*a) : (d:R)∣a*h-b*c := by
      apply cancel_head (show starter (G.C+G.E) from G.lead)
      rw [show (G.C+G.E)*(a*h-b*c)=(G.C*h-G.E*c)*(a+b)-
             (G.C*b-G.E*a)*(c+h) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_left u _)
    obtain ⟨y,hy⟩:=both p
    obtain ⟨x,hx⟩:=dvd_neg.mpr (both q)
    exact ⟨x,y,by rw [←hx];ring,hy⟩
  · rintro ⟨x,y,r⟩
    refine ⟨y+G.t*x,?_⟩
    rw [mul_add,mul_left_comm (d:R) G.t,←r.1,←r.2]
    unfold C E;ring

lemma second_ideal (x y : R) :
    congr e G.D G.J (G.t*x) y ↔
    (e:R) ∣ G.U*x+rev G.V*y := by
  have id : G.D*y-G.J*(G.t*x)=G.t*(G.U*x+rev G.V*y) := by unfold D J;ring
  unfold congr
  rw [id]
  constructor
  · intro h
    have z:=dvd_mul_of_dvd_right h (rev G.t)
    rw [←mul_assoc,mul_comm (rev G.t),G.unit,one_mul] at z
    exact z
  · intro h;exact dvd_mul_of_dvd_right h _

theorem second_side (x y : R) :
    congr e G.D G.J (G.t*x) y ↔ ∃ c h, G.relation c h x y := by
  rw [G.second_ideal]
  have sum : G.U*x+rev G.V*y=model G.a G.b x y+mate G.a G.b x y := by
    simp only [U,V,model,mate,map_sub]
    ring
  constructor
  · intro h
    have l : (e:R)∣model G.a G.b x y := by
      apply cancel_head (show starter G.U from G.fst)
      rw [show G.U*model G.a G.b x y =
        G.a*(G.U*x+rev G.V*y)-gram G.a G.b*y by
          simp only [gram,model,U,V,map_sub];ring,G.g]
      exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    rw [sum] at h
    obtain ⟨v,hv⟩:=(dvd_add_right l).mp h
    obtain ⟨c,hc⟩:=l
    exact ⟨c,v,G.forward hc hv⟩
  · rintro ⟨c,h,r⟩
    obtain ⟨u,v⟩:=G.inverse r
    rw [sum,u,v]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem pairing {c h x y u v p q : R} (r : G.relation c h x y)
    (s : G.relation u v p q) :
    (e:R)*(rev c*u+rev h*v)=(d:R)*(rev (G.t*x)*(G.t*p)+rev y*q) := by
  obtain ⟨l,k⟩:=G.inverse s
  calc
    _ = rev c*model G.a G.b p q + rev h*mate G.a G.b p q := by rw [l,k];ring
    _ = rev (rev G.a*c+rev G.b*h)*p+rev (G.a*h-G.b*c)*q := by
        simp only [model,mate,map_mul,map_add,map_sub,double_rev];ring
    _ = (d:R)*(G.t*rev G.t*rev x*p+rev y*q) := by
        rw [r.1,r.2,G.unit,map_mul,map_mul,map_natCast];ring
    _ = _ := by rw [map_mul];ring

theorem mass_eq {c h x y : R} (r : G.relation c h x y) :
    (e:ℤ)*mass c h=(d:ℤ)*mass (G.t*x) y := by
  have w:=G.pairing r r
  rw [mul_comm (rev c),mul_comm (rev h),mul_comm (rev (G.t*x)),mul_comm (rev y)] at w
  have t:=congrArg (fun f : R => f 0) w
  change ((e:R)*gram c h) 0=((d:R)*gram (G.t*x) y) 0 at t
  rw [scalar,scalar,gram_zero,gram_zero] at t;exact t

end Data
#print axioms Data.first_side
#print axioms Data.second_side
#print axioms Data.pairing
#print axioms Data.mass_eq
end
end GolayDual
