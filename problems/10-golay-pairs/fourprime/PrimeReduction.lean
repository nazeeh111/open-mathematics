import RunDescent
import QuarterMask

/-! A reduction with no unproved arithmetic hypotheses at 212 and 244.
The two equations on the quotients are the input to the second
enumeration. Exhausting that input is a separate native computation. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open BinaryFactors ValuationCases NormalizedPair

namespace FourPrimeSearch
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
local notation "F" => ZMod 2

private theorem small (h : F[X]) (degree : h.natDegree ≤ 1)
    (c : h.coeff 0=1) (e : eval 1 h=1) : h=1 := by
  have d : h.natDegree=0 ∨ h.natDegree=1 := by omega
  rcases d with l|l
  · rw [eq_C_of_natDegree_eq_zero l,c,map_one]
  · have ex := h.as_sum_range_C_mul_X_pow
    rw [l,Finset.sum_range_succ,Finset.sum_range_one,c,map_one,pow_zero,one_mul,pow_one] at ex
    have ev := congrArg (eval (1:F)) ex
    rw [e,eval_add,eval_one,eval_mul,eval_X,eval_C,mul_one] at ev
    have q : h.coeff 1=0 := by
      apply add_left_cancel (a:=(1:F))
      rw [add_zero,←ev]
    simpa [q] using ex

variable {p d : ℕ} {x y : Row} {h k : F[X]}

abbrev shorter (p : ℕ) := ∃ a b, Pair (2*p) a b

private theorem shorten (big : 2<p) (g : Pair (4*p) x y)
    (pos : 0<d) (dv : d ∣ 2*p) (reg : A (4*p) x y*(1+X^d)=Full (4*p)) :
    shorter p := by
  rw [show 4*p=2*(2*p) by omega] at g reg
  exact regular_short (by omega) pos dv g reg

private theorem top (big : 2<p) (hp : Prime (Full p))
    {u : ℕ} (u1 : 1≤u) (u2 : u≤2) (g : Pair (4*p) x y)
    (eq : A (4*p) x y=factor p 4 u*h)
    (q : Quot p (factor p 0 (3-u)) h) : shorter p := by
  have dh := q.degree
  rw [deg big hp,Nat.mul_zero] at dh
  have one := small h (by omega) q.endpoint q.odd
  have f := factors p (a:=4) (u:=u) le_rfl (by omega)
  have eg : A (4*p) x y=factor p 4 u := by rw [eq,one,mul_one]
  have opts : u=1 ∨ u=2 := by omega
  rcases opts with rfl|rfl
  · apply shorten (d:=2) big g (by decide) (dvd_mul_right _ _)
    have r : factor p 0 2=1+X^2 := by
      have z : (2:F[X])=0 := by
        have e := congrArg (C : F →+* F[X]) (show (2:F)=0 by decide +kernel)
        rw [map_ofNat,map_zero] at e
        exact e
      simp only [factor,t,pow_zero,mul_one,add_sq,z,one_pow,zero_mul,add_zero]
    rw [eg,←r]
    exact f
  · apply shorten (d:=1) big g (by decide) (one_dvd _)
    rw [eg,pow_one]
    simpa only [show 4-4=0 by decide,show 3-2=1 by decide,
        factor,pow_zero,pow_one,mul_one,t] using f

private theorem repeat_case (big : 2<p) (hp : Prime (Full p))
    (g : Pair (4*p) x y)
    (eh : A (4*p) x y=factor p 3 2*h)
    (ek : B (4*p) x y=factor p 1 1*k)
    (qh : Quot p (factor p 1 1) h)
    (qk : Quot p (factor p 3 2) k)
    (sys : h*k=common (4*p) x y) : shorter p := by
  have ep : factor p 1 1=1+X^p := by
    rw [factor,pow_one,pow_one,t,←geom,add_comm]
  have mat : factor p 3 2*(1+X^p)=Full (4*p) := by
    rw [←ep]
    exact factors p (a:=3) (u:=2) (by decide) (by decide)
  have norm : A (4*p) x y*(1+X^p)=h*Full (4*p) := by
    rw [eh,←mat]
    ring
  have dh := qh.degree
  rw [deg big hp,Nat.mul_one] at dh
  have dk := qk.degree
  rw [deg big hp] at dk
  have eq (i : ℕ) : (h*k).coeff i =
      (A (4*p) x y).coeff i * ((1+X^p)*k).coeff i := by
    rw [sys,common_coeff,ek,ep]
  have reg := quarter big hp norm (by omega) qh.odd (by omega) qk.unit eq
  rw [reg,one_mul] at norm
  exact shorten big g (by omega) (dvd_mul_left _ _) norm

structure Candidate (p : ℕ) (x y : Row) (h k : F[X]) : Prop where
  rows : Pair (4*p) x y
  start : x 0=y 0 ∧ x 0=y (4*p-1)
  orders : Pattern p (A (4*p) x y) (B (4*p) x y) 3 1
  first : A (4*p) x y=factor p 3 1*h
  second : B (4*p) x y=factor p 1 2*k
  reflected_h : Quot p (factor p 1 2) h
  reflected_k : Quot p (factor p 3 1) k
  system : h*k=common (4*p) x y

theorem reduction (big : 2<p) (odd : p%2=1) (hp : Prime (Full p))
    (r s : Row) (hr : binary (4*p) r) (hs : binary (4*p) s)
    (hc : complementary (4*p) r s) :
    shorter p ∨ ∃ x y h k, Candidate p x y h k := by
  obtain ⟨x,y,a,u,g,h0,h1,w,lo⟩ := normalized big odd hp (r:=r) (s:=s) ⟨hr,hs,hc⟩
  have pat := w
  rcases w with ⟨u1,u2,hi,ot,ot',op,op'⟩
  obtain ⟨h,eh⟩ := divides big hp ot.1 op.1
  obtain ⟨k,ek⟩ := divides big hp ot'.1 op'.1
  have f := factors p hi (show u≤3 by omega)
  have start : x 0=FromGolay.reflect (4*p) y 0 := by
    simpa [FromGolay.reflect,intReverse] using h1
  have qh := extract big hp ot op eh (nz hp _ _) f
      (constant_bit (by omega) h0) (degree (by omega) g h0) (mirror (by omega) g)
  have qk := extract big hp ot' op' ek (nz hp _ _) ((mul_comm _ _).trans f)
      (constant_bit (by omega) start) (degree (by omega) g.rev start) (mirror (by omega) g.rev)
  have prod : A (4*p) x y * B (4*p) x y=Full (4*p)*common (4*p) x y :=
    product_masks two (by omega) x y g.first g.second g.lags
  have sy := quotient_product (nz hp _ _) (nz hp _ _) f eh ek prod
  have opt : a=2 ∨ a=4 ∨ a=3 := by omega
  rcases opt with rfl|rfl|rfl
  · obtain ⟨i,j,bi,bj,c⟩ := common_square odd x y g.first g.second g.lags op.1 op'.1
    exact .inl ⟨i,j,bi,bj,c⟩
  · exact .inl (top big hp u1 u2 g eh qh)
  · rcases (show u=1 ∨ u=2 by omega) with rfl|rfl
    · exact .inr ⟨x,y,h,k,g,⟨h0,h1⟩,pat,eh,ek,qh,qk,sy⟩
    · exact .inl (repeat_case big hp g eh ek qh qk sy)

theorem length212 (r s : Row) (hr : binary 212 r) (hs : binary 212 s)
    (hc : complementary 212 r s) :
    shorter 53 ∨ ∃ x y h k, Candidate 53 x y h k :=
  reduction (p:=53) (by decide) (by decide) prime53 r s hr hs hc

theorem length244 (r s : Row) (hr : binary 244 r) (hs : binary 244 s)
    (hc : complementary 244 r s) :
    shorter 61 ∨ ∃ x y h k, Candidate 61 x y h k :=
  reduction (p:=61) (by decide) (by decide) prime61 r s hr hs hc

#print axioms reduction
#print axioms length212
#print axioms length244
end
end FourPrimeSearch
