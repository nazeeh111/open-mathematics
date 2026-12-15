import Duality

/-! Producing both determinant modules from ordinary nonwrapping
binary rows, with the signed reversal on the second side. -/
namespace GolayDual
open GolayDivision GolayShort Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

structure Endpoints (n : ℕ) (x y : Golay.Row) (s : ℤ)
    {d e : ℕ} (G : Data d e) : Prop where
  first : G.C + G.E = word n x
  second : G.C - G.E = word n y
  newFirst : G.D + G.J = -(word n x)
  newSecond : G.D - G.J = mono n s * rev (word n y)

theorem original {n d e : ℕ} (len : n=2*d*e)
    (pd : 0<d) (pe : 0<e)
    {x y : Golay.Row} (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) :
    ∃ (s : ℤ) (G : Data d e), (s=1 ∨ s= -1) ∧ Endpoints n x y s G := by
  have hn : 1<n := by rw [len];nlinarith [Nat.mul_pos pd pe]
  let s:=orient n x y
  have sg : s=1 ∨ s= -1 := (orient_info hn hx hy).1
  have start : keep n x y s 0 := (orient_info hn hx hy).2
  let t:=mono n s
  let u:=part n x y s x
  let v:=part n x y s y
  have h₁ : starter u := by
    constructor
    · have mem : (0:ℤ) ∈ sites n := by simp;omega
      rw [show u=part n x y s x by rfl,part_at,if_pos ⟨mem,start⟩]
      exact hx 0 (by omega)
    · intro i hi
      have m:=Finsupp.mem_support_iff.mp hi
      change part n x y s x i≠0 at m
      by_contra! hi'
      simp [part_at,show i ∉ sites n by rw [mem_sites];omega] at m
  have h₂ : gram u v=(n:R) := (part_gram hn hx hy hc sg).1
  have hx' : word n x=model u v 1 t := (part_factor hn hx hy hc sg).2.1
  have hy' : word n y=mate u v 1 t := (part_factor hn hx hy hc sg).2.2
  obtain ⟨ta,sa⟩:=part_info n x y s hx
  obtain ⟨tb,sb⟩:=part_info n x y s hy
  have dd : (2:R) ∣ u-v:=twice_equal ta tb (sa.trans sb.symm)
  obtain ⟨b,hb⟩:=dd
  let a:=u-b
  have ua : u=a+b := by unfold a;ring
  have vb : v=a-b := by unfold a;rw [show u-b-b=u-2*b by ring,←hb];ring
  have norm : gram a b=(d:R)*(e:R) := by
    apply scalar_cancel (by decide : 0<(2:ℕ))
    have co : ((2:ℕ):R)*((d:R)*(e:R))=(n:R) := by rw [len,Nat.cast_mul,Nat.cast_mul,mul_assoc]
    rw [co,←h₂,ua,vb,Nat.cast_ofNat]
    simp only [gram,map_add,map_sub]
    ring
  have ha : starter (a+b) := by rw [←ua];exact h₁
  have ax : a+rev b*t+(b-rev a*t)=word n x := by
    rw [hx',ua,vb];simp only [model,map_sub];ring
  have byy : a+rev b*t-(b-rev a*t)=word n y := by
    rw [hy',ua,vb];simp only [mate,map_add];ring
  have lead : starter (a+rev b*t+(b-rev a*t)) := by
    rw [ax];exact word_starter (by omega) hx
  let G : Data d e := ⟨pd,pe,a,b,t,mono_unit sg n,norm,ha,lead⟩
  refine ⟨s,G,sg,ax,byy,?_,?_⟩
  · change t*rev (a-b) + -(a+b) = -(word n x)
    rw [←ax,map_sub];ring
  · change t*rev (a-b) - -(a+b) = t*rev (word n y)
    rw [←byy]
    simp only [map_add,map_sub,map_mul,double_rev]
    have et : t*rev t=1:=mono_unit sg n
    calc
      _ = t*(rev a-rev b)+(a+b)*(t*rev t) := by rw [et];ring
      _ = _ := by ring

lemma sum_mass (u v : R) :
    mass (u+v) (u-v)=2*mass u v := by
  have q : gram (u+v) (u-v)=((2:ℕ):R)*gram u v := by
    simp only [gram,map_add,map_sub,Nat.cast_ofNat];ring
  rw [←gram_zero,q,scalar,gram_zero,Nat.cast_ofNat]

theorem hadamard {d : ℕ} (o : d%2=1) (a b p q : R) :
    congr d a b p q ↔ congr d (a+b) (a-b) (p+q) (p-q) := by
  unfold congr
  rw [show (a+b)*(p-q)-(a-b)*(p+q)= -(2*(a*q-b*p)) by ring,dvd_neg]
  exact ⟨fun h=>dvd_mul_of_dvd_right h _,odd_cancel o⟩

#print axioms original
#print axioms sum_mass
#print axioms hadamard
end
end GolayDual
