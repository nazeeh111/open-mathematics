import Prophet58.Information
import Prophet58.Feedback
import Mathlib.Data.Nat.Choose.Basic

/-!
Sum the reference probability of each possible stopped suffix. The index
i counts the decisions of the other kind preceding the last decision.
This gives the unnormalised finite sums in Appendix A directly from the
reference functional. Neither the marks nor the decision rates occur.
-/

namespace Prophet58
noncomputable section
open Finset Real

def edgeTerm (a b d : ℝ) (k m i : ℕ) :=
  ((k+i).choose i:ℝ)*a^(k+1)*b^i*exp (-d*((m:ℝ)-i))

def edge (a b d : ℝ) : ℕ → ℕ → ℝ
  | 0,m => if m=0 then 0 else exp (-d*m)
  | k+1,m => ∑ i ∈ range m, edgeTerm a b d k m i

theorem edge_idle (a b d : ℝ) (k : ℕ) : edge a b d (k+1) 0 = 0 := by
  simp [edge]

theorem edge_stop (a b d : ℝ) (m : ℕ) :
    edge a b d 0 (m+1) = exp (-d*(m+1:ℝ)) := by simp [edge]

theorem term_zero (a b d : ℝ) (m i : ℕ) :
    edgeTerm a b d 0 (m+1) (i+1) = b * edgeTerm a b d 0 m i := by
  simp only [edgeTerm,zero_add,Nat.choose_self,Nat.cast_succ,
    show (m:ℝ)+1-(i+1) = (m:ℝ)-i by ring,pow_succ b]
  ring

theorem term_succ (a b d : ℝ) (k m i : ℕ) :
    edgeTerm a b d (k+1) (m+1) (i+1) = a*edgeTerm a b d k (m+1) (i+1)
      + b*edgeTerm a b d (k+1) m i := by
  unfold edgeTerm
  rw [show k+1+(i+1)=(k+1+i)+1 by omega,Nat.choose_succ_succ',
    show k+(i+1)=k+1+i by omega,Nat.cast_add]
  simp only [Nat.cast_succ,show (m:ℝ)+1-(i+1)=(m:ℝ)-i by ring]
  rw [pow_succ a (k+1),pow_succ b i]
  ring

theorem edge_step (a b d : ℝ) (k m : ℕ) :
    edge a b d (k+1) (m+1) =
      a*edge a b d k (m+1) + b*edge a b d (k+1) m := by
  cases k with
  | zero =>
    rw [edge_stop,edge,edge,Finset.sum_range_succ',Finset.mul_sum]
    simp only [term_zero]
    unfold edgeTerm
    simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,pow_one,
      mul_one,Nat.cast_succ,Nat.cast_zero,sub_zero]
    ring
  | succ k =>
    rw [edge,edge,edge,Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [term_succ,Finset.sum_add_distrib,← Finset.mul_sum]
    have ht : edgeTerm a b d (k+1) (m+1) 0 = a * edgeTerm a b d k (m+1) 0 := by
      simp only [edgeTerm,Nat.choose_zero_right,pow_succ a (k+1)]
      ring
    rw [ht]
    ring

def stoppedMoment (a s d : ℝ) (k m : ℕ) :=
  edge a (1-a) (a*s) k m + edge (1-a) a d m k

theorem reference_eq {k m : ℕ} {t : Tree} (h : Fits k m t) (ha : 0 < k+m)
    (a s d : ℝ) : reference a s d t = stoppedMoment a s d k m := by
  unfold stoppedMoment
  induction h with
  | full b =>
    cases b with
    | zero => omega
    | succ b =>
      rw [reference,edge_stop,edge_idle,Nat.cast_succ,add_zero]
  | forced k c => rw [reference,edge_idle,edge_stop,zero_add]
  | step p w z hs hr ihs ihr =>
    rw [reference,ihs (by omega),ihr (by omega),edge_step,edge_step (1-a)]
    unfold mix
    ring

theorem deficit_test {m k : ℕ} {t : Tree} {A : Functional}
    {r cap s u H₀ z : ℝ}
    (h : Allocated m t A)
    (v : Valid (m+2) cap (feedback m) (m+2) (m+2) t)
    (ht : Fits (k+1) (m+2) t) (hp : Pooled k m r A)
    (hH : info k m ≤ H₀) (hz : z/(k+1:ℝ) ≤ 1)
    (hs : 0 < s+u-H₀/(k+1:ℝ))
    (upper : stoppedMoment (rate k m) s (forcePrice (rate k m) u) (k+1) (m+2)
      < exp (-H₀-(s+u-H₀/(k+1:ℝ))*z)) :
    z < (k+1:ℝ)*(1-r) := by
  have ha := rate_bounds k m
  have hr := reference_pos ha.1 ha.2 s (forcePrice (rate k m) u) t
  have q := stopped_bound h v ht hp s u
  rw [reference_eq ht (by omega)] at hr q
  rw [← (exact_masses h ht hp).1]
  refine moment_test hr hH hz ?_ upper q
  exact hs.trans_le (sub_le_sub_left (div_le_div_of_nonneg_right hH (by positivity)) _)

end
end Prophet58
