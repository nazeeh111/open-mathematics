import StairRanks
import StairAll

/-! Counts of false sampled splits and of feasible splits with no
guillotine layout, grouped by the number q of complete blocks. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset Fifteen Progression

variable {d g p q e r k : ℕ}

private theorem column (hr : 0<r) (le : r≤p) :
    (∑ e ∈ range (p+1), sampleFee (p+1) e r)=max r (p-r) := by
  have eq (e) : sampleFee (p+1) e r=(if e<max r (p-r) then 1 else 0) := by
    unfold sampleFee
    split_ifs <;> omega
  rw [sum_congr rfl (fun e _ => eq e),← sum_filter]
  have inside : (range (p+1)).filter (fun e => e<max r (p-r))=range (max r (p-r)) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [inside,sum_const,smul_eq_mul,card_range,mul_one]

theorem sample_sum (p : ℕ) :
    (∑ e ∈ range (p+1), ∑ r ∈ range (p+1), sampleFee (p+1) e r)+quarter p=p*p := by
  rw [sum_comm,← quarter_sum,← sum_add_distrib,sum_range_succ']
  have value (i) (hi : i ∈ range p) :
      (∑ e ∈ range (p+1), sampleFee (p+1) e (i+1))+min (p-(i+1)) (i+1)=p := by
    have := mem_range.mp hi
    rw [column (by omega) (by omega)]
    omega
  rw [sum_congr rfl value]
  simp [sampleFee]

theorem cut_sum (p : ℕ) :
    (∑ e ∈ range (p+1), ∑ r ∈ range (p+1), cutFee (p+1) e r)=
      quarter p+p*(p+quarter (p-1)) := by
  simpa only [fee,cutFee,Nat.sub_zero] using fee_sum p 0

noncomputable def errors (d g q e r : ℕ) : Finset ℕ := by
  classical
  let l := vertical d q e+r
  exact (range (horizontal d g q e+1)).filter fun k => Sampled d g k l ∧
    ¬RealSplit (width d g) (board d g) (short d g) (long d g) k l

noncomputable def forced (d g q e r : ℕ) : Finset ℕ := by
  classical
  let l := vertical d q e+r
  exact (range (horizontal d g q e+1)).filter fun k =>
    RealSplit (width d g) (board d g) (short d g) (long d g) k l ∧
    ¬Guillotine (width d g) (board d g) (short d g) (long d g) k l

theorem Quota.errors_iff (a : Quota d g q e r) :
    k ∈ errors d g q e r ↔ Sampled d g k (vertical d q e+r) ∧
    ¬RealSplit (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) := by
  classical
  simp only [errors,mem_filter,mem_range,a.charge]
  exact ⟨fun h => h.2,fun h => ⟨by have := h.1; omega,h⟩⟩

theorem Quota.forced_iff (a : Quota d g q e r) :
    k ∈ forced d g q e r ↔
    RealSplit (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) ∧
    ¬Guillotine (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) := by
  classical
  simp only [forced,mem_filter,mem_range,a.real]
  exact ⟨fun h => h.2,fun h => ⟨by have := h.1; omega,h⟩⟩

theorem Quota.errors_card (a : Quota d g q e r) :
    (errors d g q e r).card+sampleFee d e r=fee d q e r := by
  have eq : errors d g q e r=
      Ico (horizontal d g q e-r-fee d q e r+1) (horizontal d g q e-r-sampleFee d e r+1) := by
    ext i
    rw [a.errors_iff,a.charge,a.real,mem_Ico,sampleFee]
    have room := a.comparison
    unfold sampleFee at room
    omega
  rw [eq,Nat.card_Ico]
  have := a.comparison
  omega

theorem Quota.forced_card (a : Quota d g q e r) :
    (forced d g q e r).card+fee d q e r=cutFee d e r := by
  have eq : forced d g q e r=
      Ico (horizontal d g q e-r-cutFee d e r+1) (horizontal d g q e-r-fee d q e r+1) := by
    ext i
    rw [a.forced_iff,a.real,a.guillotine,mem_Ico]
    have := a.comparison
    omega
  rw [eq,Nat.card_Ico]
  have := a.comparison
  omega

private theorem quota (a : Scale d g) (lt : q<g) (x : e ∈ range d) (y : r ∈ range d) :
    Quota d g q e r :=
  ⟨a,lt.le,mem_range.mp x,mem_range.mp y,fun eq => False.elim (lt.ne eq)⟩

theorem error_count (a : Scale (p+1) g) (lt : q<g) :
    (∑ e ∈ range (p+1), ∑ r ∈ range (p+1), (errors (p+1) g q e r).card)=
      quarter p+quarter (p-q)+p*quarter (p-1-q) := by
  have eq : (∑ e ∈ range (p+1), ∑ r ∈ range (p+1),
      ((errors (p+1) g q e r).card+sampleFee (p+1) e r))=
      ∑ e ∈ range (p+1), ∑ r ∈ range (p+1), fee (p+1) q e r :=
    sum_congr rfl fun _ x => sum_congr rfl fun _ y => (quota a lt x y).errors_card
  simp only [sum_add_distrib] at eq
  linarith only [eq,sample_sum p,fee_sum p q]

theorem forced_count (a : Scale (p+1) g) (lt : q<g) :
    (∑ e ∈ range (p+1), ∑ r ∈ range (p+1), (forced (p+1) g q e r).card)+
      quarter (p-q)+p*quarter (p-1-q)=quarter p+p*quarter (p-1) := by
  have eq : (∑ e ∈ range (p+1), ∑ r ∈ range (p+1),
      ((forced (p+1) g q e r).card+fee (p+1) q e r))=
      ∑ e ∈ range (p+1), ∑ r ∈ range (p+1), cutFee (p+1) e r :=
    sum_congr rfl fun _ x => sum_congr rfl fun _ y => (quota a lt x y).forced_card
  simp only [sum_add_distrib] at eq
  linarith only [eq,cut_sum p,fee_sum p q]

#print axioms sample_sum
#print axioms cut_sum
#print axioms Quota.errors_iff
#print axioms Quota.forced_iff
#print axioms Quota.errors_card
#print axioms Quota.forced_card
#print axioms error_count
#print axioms forced_count
end PalletLoading.Support.Sampling.Profile.Stairs
