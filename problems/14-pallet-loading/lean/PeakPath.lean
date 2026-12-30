import CentralUpper

/-! A finite path from the start of the ordinary arc to the end.
Work on the original residue circle. Crossing a dirty unit in
either direction is permitted. The indicator of reachability
makes the difference across such a unit vanish. -/
namespace PalletLoading.Central.Circle
open Finset Columns

variable {d b p q r j k v m : ℕ} {T U D : ℕ → ℕ} {S : Finset ℕ}

def sweep (b p k r : ℕ) := ∑ j ∈ range k, if (p+j)%b=r then (1:ℕ) else 0
def load (b : ℕ) (T : ℕ → ℕ) (r : ℕ) :=
  ∑ p ∈ range b, T p * sweep b p 19 r

structure Balance (b v : ℕ) (T U D : ℕ → ℕ) : Prop where
  large : 59≤b
  clean : ∀ r<b, D r=0 → load b T r + U r + special b r = v
  units : ∀ r<b, 0<U r → b-30≤r ∧ D r=0

inductive Edge (b : ℕ) (T U D : ℕ → ℕ) : ℕ → ℕ → Prop where
  | tile {p} : p<b → 0<T p → Edge b T U D p ((p+19)%b)
  | unit {p} : p<b → 0<U p → Edge b T U D p ((p+1)%b)
  | forward {p} : p<b → 0<D p → Edge b T U D p ((p+1)%b)
  | backward {p} : p<b → 0<D p → Edge b T U D ((p+1)%b) p

inductive Path (b : ℕ) (T U D : ℕ → ℕ) : ℕ → Finset ℕ → Prop where
  | start : Path b T U D 0 ∅
  | step {p q S} : Path b T U D p S → Edge b T U D p q → q∉insert p S →
      Path b T U D q (insert p S)

def reachable (b : ℕ) (T U D : ℕ → ℕ) (p : ℕ) := ∃ S, Path b T U D p S

theorem Path.old (h : Path b T U D p S) : ∀ q∈S, reachable b T U D q := by
  induction h with
  | start => simp
  | @step p q S h _ _ ih =>
    intro i hi
    rcases mem_insert.mp hi with rfl|old
    · exact ⟨S,h⟩
    · exact ih i old

theorem Path.fresh (h : Path b T U D p S) : p∉S := by
  cases h with
  | start => simp
  | step _ _ clean => exact clean

theorem extends_to (h : reachable b T U D p) (e : Edge b T U D p q) :
    reachable b T U D q := by
  obtain ⟨S,path⟩ := h
  by_cases found : q∈insert p S
  · rcases mem_insert.mp found with rfl|old
    · exact ⟨S,path⟩
    · exact path.old q old
  exact ⟨insert p S,.step path e found⟩

def diff (b : ℕ) (F : ℕ → ℤ) (p : ℕ) := F ((p+1)%b) - F p

theorem telescoping (hb : 0<b) (hp : p<b) (F : ℕ → ℤ) (k : ℕ) :
    ∑ r ∈ range b, (sweep b p k r : ℤ)*diff b F r = F ((p+k)%b)-F p := by
  unfold sweep
  simp only [Nat.cast_sum,sum_mul]
  rw [sum_comm]
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [sum_range_succ,ih]
    have e : (∑ r ∈ range b,
        ((if (p+k)%b=r then (1:ℕ) else 0 : ℕ) : ℤ)*diff b F r) =
        diff b F ((p+k)%b) := by
      simp [ite_mul,sum_ite_eq,Nat.mod_lt _ hb]
    rw [e,diff,Nat.mod_add_mod,Nat.add_assoc p k 1]
    omega

theorem around (b : ℕ) (F : ℕ → ℤ) (k : ℕ) :
    ∑ r ∈ range k, diff b F (r%b) = F (k%b)-F 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,diff,Nat.mod_add_mod]
    omega

theorem ordinary_sum (hb : 0<b) (F : ℕ → ℤ) :
    (∑ r ∈ range b,(ordinary b r : ℤ)*diff b F r) = F (b-30)-F 0 := by
  have f : (range b).filter (fun r => r<b-30) = range (b-30) := by
    ext
    simp only [mem_filter,mem_range]
    omega
  unfold ordinary
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,f]
  have e := around b F (b-30)
  rw [Nat.mod_eq_of_lt (by omega : b-30<b)] at e
  exact (sum_congr rfl (fun i hi => by
    rw [Nat.mod_eq_of_lt (show i<b by have := mem_range.mp hi; omega)])).trans e

theorem total_sum (b : ℕ) (F : ℕ → ℤ) :
    (∑ r ∈ range b, diff b F r) = 0 := by
  have e := around b F b
  rw [Nat.mod_self,sub_self] at e
  exact (sum_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)])).trans e

theorem Balance.cut (h : Balance b v T U D) (F : ℕ → ℤ)
    (closed : ∀ p q, Edge b T U D p q → F p≤F q) :
    F 0≤F (b-30) := by
  have hb : 0<b := by have := h.large; omega
  have contribution (p : ℕ) (hp : p∈range b) :
      0 ≤ ∑ r ∈ range b, (T p : ℤ) * (sweep b p 19 r : ℤ)*diff b F r := by
    simp only [mul_assoc]
    rw [← mul_sum,telescoping hb (mem_range.mp hp)]
    by_cases zero : T p=0
    · simp [zero]
    exact mul_nonneg (by omega) (sub_nonneg.mpr (closed _ _ (.tile (mem_range.mp hp) (by omega))))
  have unit_part (r : ℕ) (hr : r∈range b) : 0≤(U r : ℤ)*diff b F r := by
    by_cases zero : U r=0
    · simp [zero]
    exact mul_nonneg (by omega) (sub_nonneg.mpr (closed _ _ (.unit (mem_range.mp hr) (by omega))))
  have cost : 0≤∑ r ∈ range b, ((load b T r:ℤ)+(U r:ℤ))*diff b F r := by
    simp only [load,Nat.cast_sum,Nat.cast_mul,add_mul,sum_mul,sum_add_distrib]
    rw [sum_comm]
    exact add_nonneg (sum_nonneg contribution) (sum_nonneg unit_part)
  have equal (r : ℕ) (hr : r∈range b) :
      ((load b T r:ℤ)+(U r:ℤ))*diff b F r =
      (((v:ℤ)-1)+(ordinary b r:ℤ))*diff b F r := by
    by_cases clean : D r=0
    · rw [show ((load b T r:ℤ)+(U r:ℤ))=(v:ℤ)-1+(ordinary b r:ℤ) by
        have := h.clean r (mem_range.mp hr) clean
        have := two b r
        omega]
    · have left := closed _ _ (.forward (mem_range.mp hr) (by omega))
      have right := closed _ _ (.backward (mem_range.mp hr) (by omega))
      simp [diff,le_antisymm right left]
  rw [sum_congr rfl equal] at cost
  simp only [add_mul,sum_add_distrib,← mul_sum,total_sum b,ordinary_sum hb] at cost
  omega

theorem Balance.path (h : Balance b v T U D) :
    ∃ S, Path b T U D (b-30) S := by
  classical
  let F (p : ℕ) := if reachable b T U D p then (1:ℤ) else 0
  have closed (p q : ℕ) (e : Edge b T U D p q) : F p ≤ F q := by
    by_cases yes : reachable b T U D p
    · rw [show F p=1 from if_pos yes,show F q=1 from if_pos (extends_to yes e)]
    unfold F
    rw [if_neg yes]
    split <;> decide
  have test := h.cut F closed
  have r : reachable b T U D 0 := ⟨∅,.start⟩
  by_contra no
  rw [show F 0=1 from if_pos r,show F (b-30)=0 from if_neg no] at test
  omega

#print axioms telescoping
#print axioms Balance.cut
#print axioms Balance.path
end PalletLoading.Central.Circle
