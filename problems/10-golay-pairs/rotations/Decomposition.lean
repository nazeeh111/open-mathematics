import Gate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Existence and uniqueness of normalized rational parameters from
ordinary aperiodic autocorrelations of a polynomial column. -/
namespace RationalGolay
open Finset
set_option maxHeartbeats 950000
set_option Elab.async false
variable {v : Col} {n : ℕ}

lemma last_first (s : start v) (f : finite (n+1) v) (g : good (n+1) v)
    (hn : 0<n) : (v n).1=0 := by
  have h:=g n hn
  unfold ac at h
  rw [sum_range_succ' _ n] at h
  have tail : (∑ i ∈ range n, dot (v (i+1)) (v (i+1+n)))=0 := by
    apply sum_eq_zero
    intro i _
    rw [f (i+1+n) (by omega)]
    simp [dot]
  unfold start at s
  rw [tail] at h
  simpa only [zero_add,s,dot,one_mul,zero_mul,add_zero] using h

lemma finite_peel (s : start v) (f : finite (n+1) v) (g : good (n+1) v)
    (hn : 0<n) : finite n (peel v) := by
  intro i hi
  have h : (v i).1=0 := by
    rcases hi.eq_or_lt with e|e
    · rw [←e]
      exact last_first s f g hn
    · rw [f i (by omega)]
  simp [peel,undo,h,f (i+1) (by omega)]

theorem ac_peel (s : start v) (f : finite (n+1) v) (g : good (n+1) v)
    (hn : 0<n) (k : ℕ) :
    (1+(v 1).2^2)*ac (peel v) n k=ac v (n+1) k := by
  let a (i : ℕ) := (v i).1*(v (i+k)).1
  let b (i : ℕ) := (v i).2*(v (i+k)).2
  have eq (i : ℕ) :
      (1+(v 1).2^2)*dot (peel v i) (peel v (i+k)) = a i + b (i+1) := by
    unfold peel a b
    rw [undo_dot, show i+k+1=i+1+k by omega]
  have la : a n=0 := by simp [a,last_first s f g hn]
  have lb : b 0=0 := by unfold start at s; simp [b,s]
  unfold ac
  rw [mul_sum]
  simp only [eq]
  change (∑ i ∈ range n, (a i + b (i+1))) = ∑ i ∈ range (n+1), (a i + b i)
  rw [sum_add_distrib,sum_add_distrib,sum_range_succ a,sum_range_succ' b,la,lb,
      add_zero,add_zero]

theorem decompose (s : start v) (f : finite (n+1) v) (g : good (n+1) v) :
    ∃ L : List ℚ, L.length=n ∧ run L=v ∧ cost L=ac v (n+1) 0 := by
  induction n generalizing v with
  | zero =>
    refine ⟨[],rfl,?_,?_⟩
    · funext i
      cases i with
      | zero => exact Eq.symm s
      | succ i => simpa [run,one] using (f (i+1) (by omega)).symm
    · unfold start at s
      simp [cost,ac,s,dot]
  | succ n ih =>
    have hp : 0 < n+1 := Nat.succ_pos n
    have g' : good (n+1) (peel v) := by
      intro k hk
      have e:= ac_peel s f g hp k
      rw [g k hk] at e
      exact (mul_eq_zero.mp e).resolve_left (pos _).ne'
    obtain ⟨L,len,eq,c⟩ := ih (start_peel s) (finite_peel s f g hp) g'
    refine ⟨(v 1).2::L, by simp [len],?_,?_⟩
    · rw [run,eq,gate_peel s]
    · rw [cost,c,ac_peel s f g hp]

#print axioms last_first
#print axioms ac_peel
#print axioms decompose
end RationalGolay
