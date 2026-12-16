import NormalizedPair
import FactorSplit

/-! The single irreducible factor case, from the original aperiodic
binary hypotheses. Unlike the split factors at 164 both 53 and 61
give just one nontrivial irreducible factor. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open BinaryFactors ValuationCases NormalizedPair

namespace FourPrimeSearch
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
local notation "F" => ZMod 2

theorem two : ∀ z : F, z=0 ∨ z=1 := by decide +kernel

theorem full_eq (n : ℕ) : Full n = ∑ i ∈ Finset.range n, X^i := by
  unfold Full Low mask enc
  apply Finset.sum_congr rfl
  intro i h
  simp [indicator,unitRow,Finset.mem_range.mp h]

theorem full_coeff (n i : ℕ) :
    (Full n).coeff i=if i<n then 1 else 0 := by
  simp [Full,Low,mask_coeff,unitRow]

theorem twice (a : F[X]) : a+a=0 := by
  have h := congrArg (C : F →+* F[X]) (show (2:F)=0 by decide +kernel)
  rw [map_ofNat,map_zero] at h
  rw [←two_mul,h,zero_mul]

theorem geom (n : ℕ) : X^n+1=(1+X)*Full n := by
  rw [add_comm,full_eq]
  induction n with
  | zero => simp [twice]
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,←ih,add_mul,one_mul,←add_assoc,
        add_assoc (1:F[X]) (X^n) (X^n),twice,add_zero,pow_succ']

theorem double (m : ℕ) :
    Full (m+m)=(1+X)*(Full m)^2 := by
  have a : Full (m+m)=(1+X^m)*Full m := by
    rw [full_eq,full_eq, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
    simp [pow_add]
  rw [a,add_comm (1:F[X]),geom]
  ring

theorem factors4 (p : ℕ) : Full (4*p)=t^3*(Full p)^4 := by
  rw [show 4*p=(p+p)+(p+p) by omega,double,double]
  unfold t
  ring

variable {p : ℕ}
theorem degFull (pos : 0<p) : (Full p).natDegree=p-1 := by
  cases p with
  | zero => omega
  | succ n => exact full_degree n

theorem palFull (pos : 0<p) : (Full p).reverse=Full p := by
  ext i
  rw [Polynomial.reverse,degFull pos,coeff_reflect,full_coeff,full_coeff]
  by_cases h : i≤p-1
  · rw [revAt_le h,if_pos (by omega),if_pos (by omega)]
  · simp [revAt,h,show ¬i<p by omega]

theorem distinct {p x : F[X]} (hp : Prime p) (hx : Prime x) (neq : p ≠ x) : ¬p ∣ x := by
  intro h
  obtain ⟨a,ha⟩ := h
  have un : IsUnit a := (hx.irreducible.isUnit_or_isUnit ha).resolve_left hp.not_unit
  obtain ⟨r,hr,rfl⟩ := Polynomial.isUnit_iff.mp un
  have q := (two r).resolve_left hr.ne_zero
  rw [q,map_one,mul_one] at ha
  exact neq ha.symm


theorem sep (big : 2<p) : Full p≠t := by
  intro h
  have e := degFull (p:=p) (by omega)
  rw [h,t_degree] at e
  omega

theorem interval_scalar (big : 2<p) (hp : Prime (Full p)) :
    Order t (Full (4*p)) 3 := by
  rw [factors4]
  exact Order.initial t_prime.ne_zero
    (fun d => distinct t_prime hp (Ne.symm (sep big)) (t_prime.dvd_of_dvd_pow d)) _

theorem interval_prime_order (big : 2<p) (hp : Prime (Full p)) :
    Order (Full p) (Full (4*p)) 4 := by
  rw [factors4,mul_comm]
  exact Order.initial hp.ne_zero
    (fun d => distinct hp t_prime (sep big) (hp.dvd_of_dvd_pow d)) _

def Pattern (p : ℕ) (s v : F[X]) (a u : ℕ) : Prop :=
  1≤u ∧ u≤2 ∧ a≤4 ∧ Order t s u ∧ Order t v (3-u) ∧
    Order (Full p) s a ∧ Order (Full p) v (4-a)

theorem pos {f x : F[X]} {k : ℕ} (h : Order f x k) (d : f ∣ x) : 0<k := by
  by_contra hn
  have no := h.2
  rw [show k=0 by omega,zero_add,pow_one] at no
  exact no d

theorem orders (big : 2<p) (odd : p%2=1) (hp : Prime (Full p))
    {r s : Row} (g : Pair (4*p) r s) :
    ∃ a u, Pattern p (A (4*p) r s) (B (4*p) r s) a u := by
  have dn {x y : Row} (h : Pair (4*p) x y) : t ∣ A (4*p) x y := by
    rw [t_eq]
    apply dvd_iff_isRoot.mpr
    rw [show 4*p=2*p+2*p by omega] at h ⊢
    exact weight_zero (by omega) (by omega) x y h.first h.second h.lags
  have ot : Order t (A (4*p) r s*B (4*p) r s) 3 := by
    apply (Order.congr (y:=Full (4*p)) _).mpr (interval_scalar big hp)
    intro i
    exact exact_orders two (by omega) r s g.first g.second g.lags t_prime t_pal
      (by rw [t_degree]; decide) (by simp [t]) i
  have op : Order (Full p) (A (4*p) r s*B (4*p) r s) 4 := by
    apply (Order.congr (y:=Full (4*p)) _).mpr (interval_prime_order big hp)
    intro i
    exact exact_orders two (by omega) r s g.first g.second g.lags hp (palFull (by omega))
      (by rw [degFull (by omega)];omega)
      (by rw [full_coeff,if_pos (by omega)]; exact one_ne_zero) i
  obtain ⟨u,v,uv,au,bv⟩ := ot.split t_prime
  obtain ⟨a,b,ab,al,bl⟩ := op.split hp
  have lo := pos au (dn g)
  have hi := pos bv (dn g.rev)
  exact ⟨a,u,by omega,by omega,by omega,au,by rwa [show 3-u=v by omega],
    al,by rwa [show 4-a=b by omega]⟩

theorem normalized (big : 2<p) (odd : p%2=1) (hp : Prime (Full p))
    {r s : Row} (h : Pair (4*p) r s) :
    ∃ x y a u, Pair (4*p) x y ∧ x 0=y 0 ∧ x 0=y (4*p-1) ∧
      Pattern p (A (4*p) x y) (B (4*p) x y) a u ∧ 2≤a := by
  obtain ⟨x,y,g,b,c⟩ := normalize (by omega) h
  obtain ⟨a,u,w⟩ := orders big odd hp g
  by_cases hv : 2≤a
  · exact ⟨x,y,a,u,g,b,c,w,hv⟩
  · refine ⟨x,FromGolay.reflect (4*p) y,4-a,3-u,g.rev,?_,?_,?_,by omega⟩
    · simpa [FromGolay.reflect,intReverse] using c
    · simpa [FromGolay.reflect,intReverse] using b
    · rw [reflect_twice]
      rcases w with ⟨q,k,l,m,n,o,h'⟩
      unfold Pattern
      rw [show 3-(3-u)=u by omega,show 4-(4-a)=a by omega]
      exact ⟨by omega,by omega,by omega,n,m,h',o⟩

def factor (p a u : ℕ) := t^u * (Full p)^a

variable {a u : ℕ}
theorem nz (hp : Prime (Full p)) (a u : ℕ) : factor p a u ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ t_prime.ne_zero) (pow_ne_zero _ hp.ne_zero)

theorem deg (big : 2<p) (hp : Prime (Full p)) (a u : ℕ) :
    (factor p a u).natDegree=u+(p-1)*a := by
  rw [factor,natDegree_mul (pow_ne_zero _ t_prime.ne_zero) (pow_ne_zero _ hp.ne_zero),
      natDegree_pow,natDegree_pow,t_degree,degFull (by omega),mul_one,mul_comm a]

theorem factors (p : ℕ) (ha : a≤4) (hu : u≤3) :
    factor p a u * factor p (4-a) (3-u) = Full (4*p) := by
  rw [factor,factor,factors4]
  calc
    _ = t^(u+(3-u))*(Full p)^(a+(4-a)) := by rw [pow_add,pow_add]; ring
    _ = _ := by rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hu]

private theorem pal_mul {x y : F[X]} (hx : x≠0) (hy : y≠0) (lx : x.reverse=x)
    (ly : y.reverse=y) : (x*y).reverse=x*y := by
  rw [reverse_mul (mul_ne_zero (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr hy)),lx,ly]

private theorem pal_pow {x : F[X]} (hx : x≠0) (lx : x.reverse=x) (m : ℕ) :
    (x^m).reverse=x^m := by
  induction m with
  | zero => simp [Polynomial.reverse]
  | succ m ih =>
    rw [pow_succ]
    exact pal_mul (pow_ne_zero _ hx) hx ih lx


theorem pal (big : 2<p) (hp : Prime (Full p)) (a u : ℕ) :
    (factor p a u).reverse=factor p a u :=
  pal_mul (pow_ne_zero _ t_prime.ne_zero) (pow_ne_zero _ hp.ne_zero)
    (pal_pow t_prime.ne_zero t_pal _) (pal_pow hp.ne_zero (palFull (by omega)) _)

theorem divides (big : 2<p) (hp : Prime (Full p)) {x : F[X]}
    (dt : t^u ∣ x) (dp : Full p^a ∣ x) : factor p a u ∣ x := by
  obtain ⟨v,rfl⟩ := dt
  obtain ⟨q,rfl⟩ := hp.pow_dvd_of_dvd_mul_left a
    (fun eq => distinct hp t_prime (sep big) (hp.dvd_of_dvd_pow eq)) dp
  exact ⟨q,by unfold factor; ring⟩

structure Quot (p : ℕ) (q h : F[X]) : Prop where
  degree : h.natDegree < q.natDegree
  mirror : h+Polynomial.reflect q.natDegree h=q
  endpoint : h.coeff 0=1
  odd : eval 1 h=1
  unit : ¬Full p ∣ h

theorem extract (big : 2<p) (hp : Prime (Full p)) {q h x : F[X]}
    (ord : Order t x u) (op : Order (Full p) x a) (eq : x=factor p a u*h)
    (nq : q≠0) (prod : factor p a u*q=Full (4*p)) (start : x.coeff 0=1)
    (size : x.natDegree<4*p-1) (sym : x+Polynomial.reflect (4*p-1) x=Full (4*p)) :
    Quot p q h := by
  have np := nz hp a u
  have nh : h≠0 := by intro he; simp [eq,he] at start
  have dim := congrArg natDegree prod
  rw [natDegree_mul np nq,degFull (by omega)] at dim
  rw [eq,natDegree_mul np nh] at size
  have d : h.natDegree < q.natDegree := by omega
  refine ⟨d,?_,?_,?_,FactorSplit.no_more op (dvd_mul_left _ _) eq⟩
  · have pr : Polynomial.reflect (factor p a u).natDegree (factor p a u)=factor p a u :=
      pal big hp a u
    rw [eq,←dim,reflect_mul _ _ le_rfl d.le,pr,←mul_add,←prod] at sym
    exact mul_left_cancel₀ np sym
  · rw [eq,mul_coeff_zero] at start
    exact (two _).resolve_left (by intro zero; simp [zero] at start)
  · apply (two _).resolve_left
    intro e
    apply FactorSplit.no_more ord (dvd_mul_right _ _) eq
    rw [t_eq]
    exact dvd_iff_isRoot.mpr e

#print axioms normalized
#print axioms extract
end
end FourPrimeSearch
