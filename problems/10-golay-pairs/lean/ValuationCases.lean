import BinaryFactors

/-! Exact multiplicities for agreement masks at 164. The input consists
of two binary rows and the ordinary aperiodic lag equations. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent BinaryFactors

namespace ValuationCases
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
local notation "F" => ZMod 2

def Order (p a : F[X]) (n : ℕ) : Prop :=
  p^n ∣ a ∧ ¬p^(n+1) ∣ a

variable {p x y : F[X]} {k : ℕ}

theorem Order.step (hp : p ≠ 0) :
    Order p (p*x) (k+1) ↔ Order p x k := by
  simp only [Order, pow_succ' p (k+1), pow_succ' p k, mul_dvd_mul_iff_left hp]

theorem Order.split (hp : Prime p) (h : Order p (x*y) k) :
    ∃ i j, i+j=k ∧ Order p x i ∧ Order p y j := by
  induction k generalizing x y with
  | zero =>
    have no := h.2
    rw [zero_add,pow_one,hp.dvd_mul] at no
    exact ⟨0,0,rfl,by simp [Order,not_or.mp no |>.1],by simp [Order,not_or.mp no |>.2]⟩
  | succ k ih =>
    have d : p ∣ x*y := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h.1
    rcases hp.dvd_or_dvd d with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [mul_assoc,Order.step hp.ne_zero] at h
      obtain ⟨i,j,e,l,r⟩ := ih h
      exact ⟨i+1,j,by omega,(Order.step hp.ne_zero).mpr l,r⟩
    · rw [mul_left_comm,Order.step hp.ne_zero] at h
      obtain ⟨i,j,e,l,r⟩ := ih h
      exact ⟨i,j+1,by omega,l,(Order.step hp.ne_zero).mpr r⟩

theorem Order.initial (hp : p ≠ 0) (h : ¬p ∣ x) (n : ℕ) :
    Order p (p^n*x) n := by
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero n hp)]
  exact h

theorem Order.congr (h : ∀ n : ℕ, p^n ∣ x ↔ p^n ∣ y) :
    Order p x k ↔ Order p y k := by rw [Order,Order,h,h]

private theorem two : ∀ z : F, z=0 ∨ z=1 := by decide +kernel

private theorem distinct (hp : Prime p) (hx : Prime x) (neq : p ≠ x) : ¬p ∣ x := by
  intro h
  obtain ⟨a,ha⟩ := h
  have un : IsUnit a := (hx.irreducible.isUnit_or_isUnit ha).resolve_left hp.not_unit
  obtain ⟨r,hr,rfl⟩ := Polynomial.isUnit_iff.mp un
  have q := (two r).resolve_left hr.ne_zero
  rw [q,map_one,mul_one] at ha
  exact neq ha.symm

abbrev t : F[X] := 1+X

theorem t_eq : t=X-C (1:F) := by
  have e : -(1:F)=1 := by decide +kernel
  rw [sub_eq_add_neg,←map_neg,e,map_one,add_comm]

theorem t_prime : Prime t := by rw [t_eq]; exact prime_X_sub_C _

theorem t_degree : t.natDegree=1 := by
  simpa only [map_one, t,add_comm X] using natDegree_X_add_C (1:F)

theorem t_pal : t.reverse=t := by
  ext i
  rw [Polynomial.reverse,t_degree,coeff_reflect]
  by_cases h : i ≤ 1
  · rw [revAt_le h]
    have h' : i=0 ∨ i=1 := by omega
    rcases h' with rfl|rfl <;> simp [t,coeff_one]
  · simp [revAt,h]

private theorem tl : t ≠ left := by
  intro h
  have d := t_degree
  rw [h,left_features.1] at d
  contradiction

private theorem tr : t ≠ right := by
  intro h
  have d := t_degree
  rw [h,right_features.1] at d
  contradiction

private theorem lr : left ≠ right := by
  intro h
  have c := congrArg (fun a : F[X] => a.coeff 1) h
  simp only [left,right,coeff_bit] at c
  exact (by decide +kernel : bitVal 0x17ce7d 1 ≠ bitVal 0x1b4e5b 1) c

theorem interval_t : Order t (Full 164) 3 := by
  rw [factors,mul_assoc]
  apply Order.initial t_prime.ne_zero
  intro h
  rcases t_prime.dvd_or_dvd h with a|a
  · exact distinct t_prime prime_left tl (t_prime.dvd_of_dvd_pow a)
  · exact distinct t_prime prime_right tr (t_prime.dvd_of_dvd_pow a)

theorem interval_l : Order left (Full 164) 4 := by
  rw [factors,mul_comm _ (left^4),mul_assoc]
  apply Order.initial prime_left.ne_zero
  intro h
  rcases prime_left.dvd_or_dvd h with a|a
  · exact distinct prime_left t_prime (Ne.symm tl) (prime_left.dvd_of_dvd_pow a)
  · exact distinct prime_left prime_right lr (prime_left.dvd_of_dvd_pow a)

theorem interval_r : Order right (Full 164) 4 := by
  rw [factors,mul_comm _ (right^4)]
  apply Order.initial prime_right.ne_zero
  intro h
  rcases prime_right.dvd_or_dvd h with a|a
  · exact distinct prime_right t_prime (Ne.symm tr) (prime_right.dvd_of_dvd_pow a)
  · exact distinct prime_right prime_left (Ne.symm lr) (prime_right.dvd_of_dvd_pow a)

def Pattern (x y : F[X]) (a b u : ℕ) : Prop :=
  1 ≤ u ∧ u ≤ 2 ∧ a ≤ 4 ∧ b ≤ 4 ∧
  Order t x u ∧ Order t y (3-u) ∧
  Order left x a ∧ Order left y (4-a) ∧
  Order right x b ∧ Order right y (4-b)

private theorem Order.pos (h : Order p x k) (d : p ∣ x) : 0<k := by
  by_contra hn
  have no := h.2
  rw [show k=0 by omega,zero_add,pow_one] at no
  exact no d

theorem exact_pattern (r s : Row) (hr : binary 164 r) (hs : binary 164 s)
    (hc : complementary 164 r s) :
    ∃ a b u, Pattern (Low 164 (agree 164 r s))
      (Low 164 (agree 164 r (FromGolay.reflect 164 s))) a b u := by
  let A := Low 164 (agree 164 r s)
  let B := Low 164 (agree 164 r (FromGolay.reflect 164 s))
  have da : t ∣ A := by
    rw [t_eq]
    exact dvd_iff_isRoot.mpr (weight_zero (n:=82) (by decide) (by decide) r s hr hs hc)
  have db : t ∣ B := by
    rw [t_eq]
    apply dvd_iff_isRoot.mpr
    apply weight_zero (n:=82) (by decide) (by decide) _ _ hr
    · intro i hi
      simp only [FromGolay.reflect,intReverse,if_pos (show i≤164-1 by omega)]
      exact hs _ (by omega)
    · intro k hk hk'
      rw [corr_reflect]
      exact hc k hk hk'
  have ot : Order t (A*B) 3 := by
    apply (Order.congr (y:=Full 164) _).mpr interval_t
    intro i
    exact exact_orders two (by decide) r s hr hs hc t_prime t_pal
      (by rw [t_degree]; decide) (by simp [t]) i
  have ol : Order left (A*B) 4 := by
    apply (Order.congr (y:=Full 164) _).mpr interval_l
    intro i
    rw [factors]
    exact product_orders r s hr hs hc left (.inl rfl) i
  have orr : Order right (A*B) 4 := by
    apply (Order.congr (y:=Full 164) _).mpr interval_r
    intro i
    rw [factors]
    exact product_orders r s hr hs hc right (.inr rfl) i
  obtain ⟨u,v,uv,au,bv⟩ := ot.split t_prime
  obtain ⟨a,c,ac,al,cl⟩ := ol.split prime_left
  obtain ⟨b,d,bd,br,dr⟩ := orr.split prime_right
  have h1 := au.pos da
  have h2 := bv.pos db
  refine ⟨a,b,u,by omega,by omega,by omega,by omega,au,?_,al,?_,br,?_⟩
  · rw [show 3-u=v by omega]; exact bv
  · rw [show 4-a=c by omega]; exact cl
  · rw [show 4-b=d by omega]; exact dr

theorem Pattern.swap {a b u : ℕ} (h : Pattern x y a b u) :
    Pattern y x (4-a) (4-b) (3-u) := by
  rcases h with ⟨hu,hu',ha,hb,l,r,s,m,n,o⟩
  unfold Pattern
  rw [show 3-(3-u)=u by omega,show 4-(4-a)=a by omega,show 4-(4-b)=b by omega]
  exact ⟨by omega,by omega,by omega,by omega,r,l,m,s,o,n⟩

def Oriented (x y : F[X]) : Prop :=
  ∃ a b u, Pattern x y a b u ∧ (4<a+b ∨ (4=a+b ∧ u=2))

theorem oriented (r s : Row) (hr : binary 164 r) (hs : binary 164 s)
    (hc : complementary 164 r s) :
    let A := Low 164 (agree 164 r s)
    let B := Low 164 (agree 164 r (FromGolay.reflect 164 s))
    Oriented A B ∨ Oriented B A := by
  intro A B
  obtain ⟨a,b,u,h⟩ := exact_pattern r s hr hs hc
  by_cases hi : 4<a+b ∨ (4=a+b ∧ u=2)
  · exact .inl ⟨a,b,u,h,hi⟩
  · have u1 := h.1
    have u2 := h.2.1
    have a4 := h.2.2.1
    have b4 := h.2.2.2.1
    exact .inr ⟨4-a,4-b,3-u,h.swap,by omega⟩

#print axioms exact_pattern
#print axioms oriented
end
end ValuationCases
