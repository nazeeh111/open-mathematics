import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-! Rigidity for two sign columns with their Laurent Gram entries
shifted by the reversal degree. We work with integer polynomials. -/
open Polynomial
namespace ColumnSigns
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
local notation "F" => ZMod 2

def ρ : ℤ[X] →+* F[X] := mapRingHom (Int.castRingHom F)

theorem coeff (p : ℤ[X]) (i : ℕ) : (ρ p).coeff i = (p.coeff i : F) := by
  change (p.map (Int.castRingHom F)).coeff i=_
  rw [coeff_map]
  rfl

theorem even (z : ℤ) : (z : F)=0 ↔ z%2=0 := by
  have eq : (z : F) = ((z%2:ℤ) : F) := by
    calc
      _ = ((z%2+2*(z/2):ℤ) : F) := by rw [show z%2+2*(z/2)=z by omega]
      _ = _ := by
        rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (2:F)=0 by decide]
        simp
  rw [eq]
  rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> simp [h]

theorem kernel (p : ℤ[X]) : ρ p=0 ↔ 2 ∣ p := by
  have c := C_dvd_iff_dvd_coeff (2:ℤ) p
  rw [map_ofNat] at c
  rw [c]
  constructor
  · intro h i
    apply Int.dvd_of_emod_eq_zero
    rw [←even,←coeff,h,coeff_zero]
  · intro h
    ext i
    rw [coeff,coeff_zero,even]
    exact Int.emod_eq_zero_of_dvd (h i)

def Same (p w : ℤ[X]) :=
  ∀ i, (p.coeff i=0 ∧ w.coeff i=0) ∨
    ((p.coeff i=1 ∨ p.coeff i= -1) ∧ (w.coeff i=1 ∨ w.coeff i= -1))

variable {p q u v w z N G D : ℤ[X]}

theorem Same.symm (h : Same p w) : Same w p := by
  intro i
  rcases h i with a|a
  · exact Or.inl a.symm
  · exact Or.inr a.symm

theorem Same.neg (h : Same p w) : Same p (-w) := by
  intro i
  rw [coeff_neg]
  have e := h i
  omega

theorem Same.reduction (h : Same p w) : ρ p=ρ w := by
  ext i
  rw [coeff,coeff,←sub_eq_zero,←Int.cast_sub,even]
  have e := h i
  omega

theorem Same.half (h : Same p w) :
    ∃ z : ℤ[X], w-p=2*z ∧ (ρ z).natDegree ≤ (ρ p).natDegree ∧
       (ρ z=0 → w=p) ∧ (ρ z=ρ p → w= -p) := by
  obtain ⟨z,hz⟩ := (kernel (w-p)).mp (by rw [map_sub,h.reduction,sub_self])
  have c : (2:ℤ[X])=C (2:ℤ) := by rw [map_ofNat]
  have val (i : ℕ) : w.coeff i-p.coeff i=2*z.coeff i := by
    rw [←coeff_sub,hz,c,coeff_C_mul]
  refine ⟨z,hz,?_,?_,?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have zero := coeff_eq_zero_of_natDegree_lt hi
    rw [coeff,even] at zero
    rw [coeff,even]
    have a := val i
    have b := h i
    omega
  · intro e
    ext i
    have eq := congrArg (fun t : F[X] => t.coeff i) e
    dsimp only at eq
    rw [coeff,coeff_zero,even] at eq
    have a := val i
    have b := h i
    omega
  · intro e
    ext i
    rw [coeff_neg]
    have eq := congrArg (fun t : F[X] => t.coeff i) e
    dsimp only at eq
    rw [coeff,coeff,←sub_eq_zero,←Int.cast_sub,even] at eq
    have a := val i
    have b := h i
    omega

theorem multiplier {a b c e r : F[X]} {d : ℕ} (start : a.coeff 0 ≠ 0)
    (sz : c.natDegree≤a.natDegree)
    (one : X^d*c=a*r) (two : X^d*e=b*r) :
    (c=0 ∧ e=0) ∨ (c=a ∧ e=b) := by
  have nz : (X:F[X])^d ≠0 := pow_ne_zero d X_ne_zero
  have na : a≠0 := by intro h;apply start;rw [h,coeff_zero]
  obtain ⟨f,hf⟩ := prime_X.pow_dvd_of_dvd_mul_left d
    (fun h => start (X_dvd_iff.mp h)) (show X^d ∣ a*r from ⟨c,one.symm⟩)
  rw [hf,mul_left_comm a] at one
  rw [hf,mul_left_comm b] at two
  have l := mul_left_cancel₀ nz one
  have r' := mul_left_cancel₀ nz two
  by_cases zero : f=0
  · left
    simp only [l,r',zero,mul_zero,and_self]
  · rw [l,natDegree_mul na zero] at sz
    have eq : f=1 := by
      have small : f.natDegree=0 := by omega
      have options : ∀ x : F, x=0 ∨ x=1 := by decide +kernel
      have non : f.coeff 0≠0 := by
        intro h
        apply zero
        rw [eq_C_of_natDegree_eq_zero small,h,map_zero]
      rw [eq_C_of_natDegree_eq_zero small,(options _).resolve_left non,map_one]
    right
    simp [l,r',eq]

/-- Once the coordinate of the chosen reference vector equals the
divided norm modulo two, the column agrees up to one common sign. -/
theorem aligned {d : ℕ} (start : (ρ p).coeff 0≠0)
    (a : Same p w) (b : Same q z) (c : ρ u=ρ p) (e : ρ v=ρ q)
    (den : ρ N=X^d) (typ : ρ G=X^d) (res : ρ D=0)
    (one : N*w=G*p+D*u) (two : N*z=G*q+D*v) :
    (w=p ∧ z=q) ∨ (w= -p ∧ z= -q) := by
  obtain ⟨w',hw,sz,wa,wb⟩ := a.half
  obtain ⟨z',hz,_,za,zb⟩ := b.half
  obtain ⟨i,hi⟩ := (kernel (G-N)).mp (by rw [map_sub,den,typ,sub_self])
  obtain ⟨j,hj⟩ := (kernel D).mp res
  have lin {f g h k : ℤ[X]} (eq : N*f=G*g+D*h) (diff : f-g=2*k) (split : ρ h=ρ g) :
      X^d*ρ k=ρ g*(ρ i+ρ j) := by
      have wq : N*k=i*g+j*h := by
        apply mul_left_cancel₀ (show (2:ℤ[X])≠0 from two_ne_zero)
        calc
          _ = N*(2*k) := by ring
          _ = (G-N)*g+D*h := by rw [←diff,mul_sub,eq];ring
          _ = _ := by rw [hi,hj];ring
      have wv := congrArg ρ wq
      rw [map_mul,map_add,map_mul,map_mul,den,split] at wv
      rw [wv]
      ring
  have cp := lin one hw c
  have cq := lin two hz e
  rcases multiplier start sz cp cq with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨wa l,za r⟩
  · exact .inr ⟨wb l,zb r⟩

#print axioms multiplier
#print axioms aligned
theorem Same.trans (a : Same p u) (b : Same u w) : Same p w := by
  intro i
  have c := a i
  have e := b i
  omega

/-- After shifting all three weighted Gram entries by d, the
polynomial coefficients are the ordinary reversal products. The
column (p,q) is oriented to contain site zero on its first support. -/
theorem column {d s : ℕ} (start : (ρ p).coeff 0≠0)
    (a : Same p w) (b : Same q z)
    (ap : Same p (-Polynomial.reflect d q)) (aq : Same q (Polynomial.reflect d p))
    (norm : p*Polynomial.reflect d p+q*Polynomial.reflect d q=2^s*N)
    (gram : w*Polynomial.reflect d p+z*Polynomial.reflect d q=2^s*G)
    (det : p*z-q*w=2^s*D)
    (den : ρ N=X^d) (typ : ρ G=0 ∨ ρ G=X^d) :
    (w=p ∧ z=q) ∨ (w= -p ∧ z= -q) ∨
    (w= -Polynomial.reflect d q ∧ z=Polynomial.reflect d p) ∨
    (w= Polynomial.reflect d q ∧ z= -Polynomial.reflect d p) := by
  have nn : (2:ℤ[X])^s ≠ 0 := pow_ne_zero s two_ne_zero
  have one : N*w=G*p+D*(-Polynomial.reflect d q) := by
    apply mul_left_cancel₀ nn
    rw [mul_add,←mul_assoc,←norm,←mul_assoc,←gram,←mul_assoc,←det]
    ring
  have two : N*z=G*q+D*(Polynomial.reflect d p) := by
    apply mul_left_cancel₀ nn
    rw [mul_add,←mul_assoc,←norm,←mul_assoc,←gram,←mul_assoc,←det]
    ring
  have reduced : ρ N=ρ G+ρ D := by
    have h := congrArg ρ one
    rw [map_mul,map_add,map_mul,map_mul,←a.reduction,←ap.reduction,←add_mul] at h
    apply mul_right_cancel₀ _ h
    intro hz
    rw [hz,coeff_zero] at start
    exact start rfl
  rcases typ with low|high
  · have high : ρ D=X^d := by rwa [low,zero_add,den,eq_comm] at reduced
    have initial : (ρ (-Polynomial.reflect d q)).coeff 0≠0 := by rw [←ap.reduction];exact start
    rw [add_comm] at one two
    have e := aligned initial (ap.symm.trans a) (aq.symm.trans b) ap.reduction aq.reduction
      den high low one two
    rw [neg_neg] at e
    exact Or.inr (Or.inr e)
  · have low : ρ D=0 := by
      rw [den,high] at reduced
      exact add_left_cancel (a:=(X:F[X])^d) (by rw [←reduced,add_zero])
    rcases aligned start a b ap.reduction.symm aq.reduction.symm den high low one two with e|e
    · exact .inl e
    · exact .inr (.inl e)

#print axioms column
end
end ColumnSigns
