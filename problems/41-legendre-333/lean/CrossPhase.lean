import CrossFrob

/-! Divisibility by the full squared prime and a signed monomial multiplier. -/
namespace Legendre.Cross
open Finset
noncomputable section
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
variable {n p : ℕ} [NeZero n]

theorem drop_p (a : R n) : reduce p ((p:R n)*a) = 0 := by
  apply (reduce_zero p _).mpr
  exact ⟨a,rfl⟩

theorem kill_quotient [f : Fact (Nat.Prime p)]
    (k : C n) (h : k*(p:C n)=1) {b z w : R n}
    (eq : reduce p b = reduce p z * reduce p (adj w))
    (zero : reduce p b * (reduce p (adj w))^p = 0) : reduce p b = 0 := by
  have pow : (reduce p b)^(p+1)=0 := by
    rw [pow_succ]
    nth_rw 1 [eq]
    rw [mul_pow,mul_assoc,mul_comm _ (reduce p b),zero,mul_zero]
  apply modFrob_cancel k h
  apply modFrob_cancel k h
  rw [← pow_mul]
  have lower : p+1 ≤ p*p := by
    have hp := f.out.two_le
    nlinarith
  rw [← Nat.add_sub_of_le lower,pow_add,pow,zero_mul]

theorem square_quotient [f : Fact (Nat.Prime p)]
    (k : C n) (h : k*(p:C n)=1) {w : R n} (norm : w*adj w=(p:R n)^2) :
    ∃ u : R n, perm k p h w * adj w = (p:R n)^2*u := by
  obtain ⟨z,hz⟩ := frob_step k h w
  let b : R n := w^(p-1)*p + z*adj w
  have he : perm k p h w * adj w = p*b := by
    rw [hz,add_mul]
    have hpow : w^p = w^(p-1)*w := by rw [← pow_succ,Nat.sub_add_cancel f.out.pos]
    rw [hpow,mul_assoc _ w,norm]
    dsimp only [b]
    ring
  have hu : b * perm k p h (adj w) = p*adj w := by
    apply cancel_int f.out.pos
    rw [← mul_assoc,← he,mul_right_comm,← map_mul,norm,map_pow,map_natCast]
    ring
  have e : reduce p b = reduce p z * reduce p (adj w) := by
    dsimp only [b]
    rw [map_add,mul_comm _ (p:R n),drop_p,zero_add,map_mul]
  have c := congrArg (reduce (n₀:=n) p) hu
  rw [map_mul,frobReduce,drop_p] at c
  have hb := kill_quotient k h e c
  obtain ⟨u,r⟩ := (reduce_zero p _).mp hb
  exact ⟨u,by rw [he,r,pow_two,mul_assoc]⟩

theorem phase [f : Fact (Nat.Prime p)]
    (k : C n) (h : k*(p:C n)=1) {w : R n} (norm : w*adj w=(p:R n)^2) :
    ∃ u : R n, u*adj u=1 ∧ perm k p h w=u*w := by
  obtain ⟨u,hu⟩ := square_quotient k h norm
  have c : perm k p h w=u*w := by
    apply cancel_int f.out.pos
    apply cancel_int f.out.pos
    rw [← mul_assoc,← pow_two,← mul_assoc (p:R n) (p:R n), ← pow_two,
        ← mul_assoc _ u,← hu]
    calc
      _ = perm k p h w * (w * adj w) := by rw [norm,mul_comm]
      _ = _ := by ring
  refine ⟨u,?_,c⟩
  have d := congrArg (perm k p h (K:=ℤ)) norm
  rw [map_mul,perm_adj,map_pow,map_natCast,c,map_mul,mul_mul_mul_comm,norm] at d
  apply cancel_int f.out.pos
  apply cancel_int f.out.pos
  rw [← mul_assoc,← pow_two,← mul_assoc (p:R n) (p:R n),← pow_two,mul_one,mul_comm]
  exact d
end
end Legendre.Cross
