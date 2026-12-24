import CrossPhase

/-! From the integral phase to a translation modulo two. -/
namespace Legendre.Cross
open Finset
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {n p : ℕ} [NeZero n]

private theorem sqpos (x : ℤ) (u : x≠0) : 1 ≤ x*x := by
  have t : 0 < x*x := by simpa [pow_two] using sq_pos_of_ne_zero u
  omega

theorem unit_position {u : R n} (h : u*adj u=1) :
    ∃ k : C n, reduce 2 u=delta k := by
  have norm : ∑ i, u i * u i = 1 := by
    have a := congrArg (fun w : R n => w 0) h
    simpa [times] using a
  have nz : ∃ i, u i ≠ 0 := by
    by_contra he
    have zero (i : C n) : u i = 0 := by by_contra g; exact he ⟨i,g⟩
    simp [zero] at norm
  obtain ⟨k,hk⟩ := nz
  have nonneg (i : C n) (_ : i ∈ univ) : 0 ≤ u i * u i := mul_self_nonneg _
  have lk : u k * u k ≤ 1 := by
    rw [← norm]
    exact single_le_sum nonneg (mem_univ k)
  have sk : u k = 1 ∨ u k = -1 := by
    have a : -1 ≤ u k ∧ u k ≤ 1 := by constructor <;> nlinarith
    omega
  refine ⟨k,?_⟩
  ext j : 1
  rw [reduce_apply,delta,AddMonoidAlgebra.single_apply]
  by_cases hj : k=j
  · subst j
    simp only [if_true]
    rcases sk with e|e <;> rw [e] <;> norm_num
    decide
  have jz : u j = 0 := by
    by_contra h'
    have both : u k*u k+u j*u j ≤ 1 := by
      rw [← norm]
      have r := sum_le_sum_of_subset_of_nonneg (subset_univ ({k,j} : Finset (C n)))
          (fun i hi _ => nonneg i hi)
      simpa [hj] using r
    linarith [sqpos _ hk,sqpos _ h']
  simp [hj,jz]

omit [NeZero n] in
private theorem delta_cancel (i : C n) (x : A n (ZMod 2)) :
    (delta i : A n (ZMod 2)) * delta (-i) * x = x := by
  rw [delta_sum,add_neg_cancel]
  exact one_mul x

theorem square_at_two {k : C n} (h : k*2=1) (x : A n (ZMod 2)) :
    perm k 2 (by exact_mod_cast h) x=x^2 :=
  modFrob (p:=2) k (by exact_mod_cast h) x

theorem monomial [f : Fact (Nat.Prime p)] (hn : n+1=2*p) (odd : (p : ZMod 2)=1)
    {w : R n} (norm : w*adj w=(p:R n)^2) :
    ∃ j : C n, reduce 2 w=delta j := by
  have g := cast_left hn
  obtain ⟨u,hu,he⟩ := phase 2 g norm
  obtain ⟨k,hk⟩ := unit_position hu
  let t := reduce 2 w
  have pc : (p:A n (ZMod 2))=1 := by
    rw [AddMonoidAlgebra.natCast_def,odd,AddMonoidAlgebra.one_def]
  have e : t*adj t=1 := by
    have z := congrArg (reduce (n₀:=n) 2) norm
    rw [map_mul,reduce_adj,map_pow,map_natCast,pc,one_pow] at z
    exact z
  have fw : (reduce 2 (perm 2 p g w))^2=t := by
    have h : (p:C n)*2=1 := by rw [mul_comm,g]
    rw [← square_at_two h]
    ext i : 1
    simp [t,← mul_assoc,g]
  rw [he,map_mul,hk,mul_pow,pow_two (delta k : A n (ZMod 2)),delta_sum] at fw
  have m : (delta (k+k) : A n (ZMod 2))*t=1 := by
    calc
      _ = (delta (k+k)*t^2)*adj t := by rw [pow_two,mul_assoc _ (t*t),mul_assoc t,e,mul_one]
      _ = 1 := by rw [show (delta (k+k) : A n (ZMod 2))*t^2 = t from fw, e]
  refine ⟨-(k+k),?_⟩
  change t=_
  rw [← delta_cancel (k+k) t,mul_comm (delta (k+k) : A n (ZMod 2)),mul_assoc,m,mul_one]
end
end Legendre.Cross
