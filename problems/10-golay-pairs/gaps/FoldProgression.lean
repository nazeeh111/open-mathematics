import FoldEnergy

/-! A progression on which all but two margins follow a prescribed
period. The short row length is the physical span plus one. -/
namespace GapFold
open Finset
set_option maxHeartbeats 4000000

private theorem sites (a : Word) {w z r : ℕ} (k : ℕ) (hr : r<w) (hz : z≤r) :
    (∑ i ∈ range (w*k+z), if i%w=r then a i else 0)=
    ∑ j ∈ range k, a (w*j+r) := by
  have whole (l : ℕ) : (∑ i ∈ range (w*l), if i%w=r then a i else 0)=
      ∑ j ∈ range l, a (w*j+r) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
      congr 1
      have h (i : ℕ) (hi : i<w) : (w*l+i)%w=i := by
        rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
      rw [sum_eq_single_of_mem r (mem_range.mpr hr),h r hr,if_pos rfl]
      intro i hi ne
      rw [h i (mem_range.mp hi),if_neg ne]
  rw [sum_range_add,whole]
  suffices (∑ j ∈ range z, if (w*k+j)%w=r then a (w*k+j) else 0)=0 by rw [this,add_zero]
  refine sum_eq_zero (fun j hj => ?_)
  simp only [mem_range] at hj
  rw [add_comm (w*k),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),if_neg (by omega)]

private def test (w r : ℕ) (s : Word) : Word :=
  fun i => if i%w=r then s (i/w) else 0

private theorem index_mod {w r : ℕ} (hr : r<w) (j p : ℕ) (hp : 0<p) :
    (w*j+r)%(w*p)=w*(j%p)+r := by
  have h : w*(j%p)+r<w*p := by
    have u:=Nat.mul_le_mul_left w (show j%p+1≤p from Nat.mod_lt _ hp)
    rw [Nat.mul_succ] at u;omega
  have e : w*j+r=w*(j%p)+r+w*p*(j/p) := by
    conv => lhs; lhs; rhs; rw [← Nat.mod_add_div j p]
    ring
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

private theorem sum_fold {p : ℕ} (u l : Word) (n : ℕ) (hp : 0<p) :
    (∑ r ∈ range p, l r * fold u n p r)=∑ i ∈ range n, l (i%p)*u i := by
  simp only [fold,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt _ hp))]

theorem estimate (u v s : Word) {w r z p k : ℕ} (hr : r<w) (hz : z≤r)
    (hp : 0<p) (hn : 0<w*k+z) (sign : ∀ j<p, s j=1 ∨ s j= -1)
    (lags : ∀ d, 0<d → d<w*k+z → corr u (w*k+z) d+corr v (w*k+z) d=0) :
    (∑ i ∈ range k, s (i%p)*v (w*i+r))^2 ≤
       (p:ℤ)*(corr u (w*k+z) 0+corr v (w*k+z) 0) := by
  have hw : 0<w := by omega
  have hwp:=Nat.mul_pos hw hp
  let l:=test w r s
  have div (j : ℕ) : (w*j+r)/w=j := by
    rw [add_comm,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hr,zero_add]
  have en : (∑ i ∈ range (w*p), l i^2)=(p:ℤ) := by
    have e (i : ℕ) : l i^2=if i%w=r then s (i/w)^2 else 0 := by
      simp only [l,test];split <;> simp
    simp_rw [e]
    have keep:=sites (fun i => s (i/w)^2) p hr (show 0≤r by omega)
    simp only [Nat.add_zero] at keep
    rw [keep]
    apply Eq.trans (b:=∑ _j ∈ range p, (1:ℤ))
    · apply sum_congr rfl
      intro j hj
      rw [div]
      rcases sign j (mem_range.mp hj) with e|e <;> rw [e] <;> norm_num
    · simp
  have value : (∑ j ∈ range (w*p), l j * fold v (w*k+z) (w*p) j)=
      ∑ i ∈ range k, s (i%p)*v (w*i+r) := by
    rw [sum_fold _ _ _ hwp]
    have e (i : ℕ) : l (i%(w*p))*v i =
        if i%w=r then s ((i%(w*p))/w)*v i else 0 := by
      rw [show l=test w r s by rfl,test,Nat.mod_mul_right_mod,ite_mul,zero_mul]
    simp_rw [e]
    rw [sites (fun i => s ((i%(w*p))/w)*v i) k hr hz]
    exact sum_congr rfl (fun i _ => by rw [index_mod hr i p hp,div])
  have cs:=sum_mul_sq_le_sq_mul_sq (range (w*p)) l (fold v (w*k+z) (w*p))
  rw [en,value] at cs
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (by omega)
  rw [←pair _ _ _ _ hwp hn lags]
  exact le_add_of_nonneg_left (sum_nonneg (fun i _ => sq_nonneg _))

#print axioms estimate
end GapFold
