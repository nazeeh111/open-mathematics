import Duals

/-! A uniform lower bound improves by a factor of two in the squared
inequality on adding one row. We use one null relation on the larger set. -/
namespace CriticalFrames.Geometry
noncomputable section
open Finset

variable {m n : ℕ} {A : ArrayR n m} {a : ℝ} {S : Sites n}

lemma Stable.synth (h : Stable A a) (hs : S.card = m) (c : Vec n) :
    a * (∑ i ∈ S, c i^2) ≤ sq (∑ i ∈ S, c i • A i) := by
  have b := h.coeff_bound hs (∑ i ∈ S, c i • A i)
  have e (i : Fin n) (hi : i ∈ S) : ip (dual A S i) (∑ j ∈ S, c j • A j) = c i := by
    rw [ip_sum,sum_eq_single_of_mem i hi]
    · rw [ip_smul,ip_comm,h.dual_ip hs.le hi hi,if_pos rfl,mul_one]
    · intro j hj he
      rw [ip_smul,ip_comm,h.dual_ip hs.le hj hi,if_neg (Ne.symm he),mul_zero]
  have he : (∑ i ∈ S, ip (dual A S i) (∑ i ∈ S, c i • A i) ^ 2) =
      ∑ i ∈ S,c i ^ 2 := sum_congr rfl (fun i hi => by rw [e i hi])
  rwa [he] at b

lemma Stable.linear_rep (h : Stable A a) (hs : S.card=m+1) (x : Vec m) :
    ∃ p c : Vec n, 0 < ∑ i ∈ S, p i^2 ∧ (∑ i ∈ S, p i • A i)=0 ∧
      (∑ i ∈ S, c i • A i)=x ∧ ∑ i ∈ S, p i*c i = 0 := by
  classical
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < S.card by omega)
  let B := S.erase k
  have hb : B.card=m := by rw [show B=S.erase k from rfl,card_erase_of_mem hk,hs]; omega
  let p (i : Fin n) := if i=k then (1:ℝ) else -ip (dual A B i) (A k)
  let d (i : Fin n) := if i=k then (0:ℝ) else ip (dual A B i) x
  have hp : 0 < ∑ i ∈ S,p i^2 := by
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨k,hk,by simp [p]⟩
  have nz : (∑ i ∈ S,p i • A i) = 0 := by
    rw [←add_sum_erase _ _ hk]
    have z : (∑ i ∈ B,p i • A i) = -(A k) := by
      conv => rhs; rw [h.coefficients hb (A k),←sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [show p i= -ip (dual A B i) (A k)
        from if_neg (mem_erase.mp hi).1, neg_smul]
    change p k • A k + (∑ i ∈ B,p i • A i) = _
    rw [z]
    simp [p]
  have dx : (∑ i ∈ S,d i • A i)=x := by
    rw [←add_sum_erase _ _ hk]
    rw [show d k = 0 from if_pos rfl,zero_smul,zero_add]
    refine Eq.trans ?_ (h.coefficients hb x).symm
    exact sum_congr rfl fun i hi => by rw [show d i=ip (dual A B i) x
      from if_neg (mem_erase.mp hi).1]
  let t := (∑ i ∈ S, p i*d i)/(∑ i ∈ S,p i^2)
  refine ⟨p,(fun i => d i-t*p i),hp,nz,?_,?_⟩
  · simp only [sub_smul,mul_smul,sum_sub_distrib,←smul_sum,dx,nz,smul_zero,sub_zero]
  · have e (i : Fin n) : p i*(d i-t*p i)=p i*d i-t*p i^2 := by ring
    simp only [e,sum_sub_distrib,←mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm

lemma Stable.extra (h : Stable A a) (hs : m < S.card) (x : Vec m) :
    2 * a * sq x ≤ ∑ i ∈ S, ip (A i) x ^ 2 := by
  obtain ⟨T,hts,ht⟩ := exists_subset_card_eq (show m+1 ≤ S.card by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hts (fun _ _ _ => sq_nonneg _))
  obtain ⟨p,c,hp,np,cx,pc⟩ := h.linear_rep ht x
  let P := ∑ i ∈ T, p i ^ 2
  let C := ∑ i ∈ T, c i ^ 2
  have aux (i : Fin n) (hi : i ∈ T) :
      a * (p i^2*C + c i^2*P) ≤ p i^2*sq x := by
    let d (j : Fin n) := p i*c j-c i*p j
    have he : (T.erase i).card=m := by rw [card_erase_of_mem hi,ht]; omega
    have b := h.synth he d
    have di : d i = 0 := by unfold d; ring
    have z : ∑ j ∈ T.erase i,d j • A j = p i • x := by
      have eq : ∑ j ∈ T, d j • A j = p i • x := by
        simp only [d,sub_smul,mul_smul,sum_sub_distrib,←smul_sum,cx,np,smul_zero,sub_zero]
      rwa [←add_sum_erase _ _ hi,di,zero_smul,zero_add] at eq
    have e : ∑ j ∈ T.erase i, d j^2 = p i^2*C + c i^2*P := by
      have eq : ∑ j ∈ T, d j^2 = p i^2*C + c i^2*P := by
        have ee (j : Fin n) : d j^2 = p i^2*c j^2+c i^2*p j^2-2*p i*c i*(p j*c j) := by
          unfold d
          ring
        simp only [ee,sum_sub_distrib,sum_add_distrib,←mul_sum,pc,mul_zero,sub_zero,C,P]
      rwa [←add_sum_erase _ _ hi,di,zero_pow (by decide : 2 ≠ 0),zero_add] at eq
    rwa [e,z,sq_smul] at b
  have b := sum_le_sum aux
  rw [←mul_sum,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul] at b
  have bound : 2*a*C ≤ sq x := by
    apply le_of_mul_le_mul_right _ hp
    change a * (P*C+C*P) ≤ P * sq x at b
    change 2*a*C*P ≤ sq x*P
    linarith only [b]
  have cs := sum_mul_sq_le_sq_mul_sq T c (fun i => ip (A i) x)
  have e : ∑ i ∈ T, c i * ip (A i) x = sq x := by
    conv => rhs; rw [sq]; lhs; rw [←cx]
    rw [sum_ip]
    simp only [smul_ip]
  rw [e] at cs
  by_cases hx : x=0
  · rw [hx,sq_zero,mul_zero]; exact sum_nonneg fun _ _ => sq_nonneg _
  have he' := mul_le_mul_of_nonneg_left cs (show 0 ≤ 2*a by linarith only [h.pos])
  have hf := mul_le_mul_of_nonneg_right bound
    (show 0 ≤ ∑ i ∈ T, ip (A i) x^2 from sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos hx)
  unfold C at hf
  linarith only [he',hf]

end
end CriticalFrames.Geometry
#print axioms CriticalFrames.Geometry.Stable.extra
