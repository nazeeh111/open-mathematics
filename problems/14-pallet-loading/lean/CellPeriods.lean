import PhaseWords
import Mathlib.Data.Nat.ModEq

/-!
For probes x < ab, the number of nonnegative representations of
x − p by a and b is zero or one. All coordinates used below are
natural numbers. In particular, if p is beyond x the answer is zero.
-/
namespace PalletLoading.Cells

variable {a b x p i j k l : ℕ}

def Reaches (a b x p : ℕ) : Prop :=
  ∃ i j : ℕ, x = p + a*i + b*j

open Classical in
noncomputable def reach (a b x p : ℕ) : ℤ :=
  if Reaches a b x p then 1 else 0

def hit (m x p : ℕ) : ℤ :=
  if p ≤ x ∧ p % m = x % m then 1 else 0

theorem hits_iff (m x p : ℕ) : (p ≤ x ∧ p % m = x % m) ↔ ∃ k, x = p + m*k := by
  constructor
  · rintro ⟨e,f⟩
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' e).mp f
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    have e : p ≤ x := by omega
    exact ⟨e,(Nat.modEq_iff_dvd' e).mpr ⟨k,by omega⟩⟩

theorem reach_diag (a b x : ℕ) : reach a b x x = 1 := by
  have h : Reaches a b x x := ⟨0,0,by simp⟩
  exact if_pos h

theorem reach_zero (a b : ℕ) (h : x < p) : reach a b x p = 0 := by
  apply if_neg
  rintro ⟨_,_,e⟩
  omega

theorem reach_symm (a b x p : ℕ) : reach a b x p = reach b a x p := by
  have sw : Reaches a b x p ↔ Reaches b a x p := by
    constructor <;> rintro ⟨i,j,h⟩ <;> exact ⟨j,i,by omega⟩
  unfold reach
  by_cases h : Reaches a b x p
  · rw [if_pos h,if_pos (sw.mp h)]
  · rw [if_neg h,if_neg (sw.not.mp h)]

theorem unique_repr (cop : a.Coprime b) (sm : x < a*b)
    (e : x = p + a*i + b*j) (f : x = p + a*k + b*l) : i = k ∧ j = l := by
  have ei := countsCongruentOfSameHeight (i:=i) (j:=k) (u:=j) (v:=l) cop.symm (by omega)
  have ej := countsCongruentOfSameHeight (i:=j) (j:=l) (u:=i) (v:=k) cop (by omega)
  have sm' : x < b*a := by rw [Nat.mul_comm]; exact sm
  have hi := Nat.lt_of_mul_lt_mul_left (show a*i < a*b by omega)
  have hk := Nat.lt_of_mul_lt_mul_left (show a*k < a*b by omega)
  have hj := Nat.lt_of_mul_lt_mul_left (show b*j < b*a by omega)
  have hl := Nat.lt_of_mul_lt_mul_left (show b*l < b*a by omega)
  exact ⟨(Nat.ModEq.eq_of_lt_of_lt ei hi hk),(Nat.ModEq.eq_of_lt_of_lt ej hj hl)⟩

theorem reach_split (a b x p : ℕ) :
    Reaches a b x p ↔ (p ≤ x ∧ p % a = x % a) ∨ Reaches a b x (p+b) := by
  rw [hits_iff]
  constructor
  · rintro ⟨i,j,h⟩
    cases j with
    | zero => exact Or.inl ⟨i,by simpa using h⟩
    | succ j =>
      rw [Nat.mul_succ] at h
      exact Or.inr ⟨i,j,by omega⟩
  · rintro (⟨i,h⟩|⟨i,j,h⟩)
    · exact ⟨i,0,by simpa using h⟩
    · exact ⟨i,j+1,by rw [Nat.mul_succ]; omega⟩

theorem reach_diff (cop : a.Coprime b) (sm : x < a*b) (p : ℕ) :
    reach a b x p - reach a b x (p+b) = hit a x p := by
  unfold reach hit
  by_cases h : p ≤ x ∧ p % a = x % a
  · have r := (reach_split a b x p).mpr (.inl h)
    have s : ¬ Reaches a b x (p+b) := by
      rintro ⟨i,j,e⟩
      obtain ⟨k,hk⟩ := (hits_iff a x p).mp h
      have h0 : x = p+a*k+b*0 := by simpa using hk
      have h1 : x = p+a*i+b*(j+1) := by rw [Nat.mul_succ]; omega
      have := (unique_repr cop sm h0 h1).2
      omega
    rw [if_pos r,if_neg s,if_pos h]
    omega
  · have r : Reaches a b x p ↔ Reaches a b x (p+b) := by
      rw [reach_split a b x p]
      simp only [h,false_or]
    by_cases e : Reaches a b x p
    · rw [if_pos e,if_pos (r.mp e),if_neg h,sub_self]
    · rw [if_neg e,if_neg (r.not.mp e),if_neg h,sub_self]

theorem reach_other (cop : a.Coprime b) (sm : x < a*b) (p : ℕ) :
    reach a b x p - reach a b x (p+a) = hit b x p := by
  rw [reach_symm a b x p,reach_symm a b x (p+a)]
  exact reach_diff cop.symm (by rw [Nat.mul_comm]; exact sm) p

/-- Reflection at a far end swaps a failed perpendicular test with a
positive original threshold, using the known residue of the start. -/
theorem reflect_pin {W : ℕ} (positive : 0 < a) (fits : p+b ≤ W)
    (deep : x+a+b ≤ W) (residue : p % a = x % a) :
    ((W-b-p) % a = (W-a-b-x) % a) ∧ (W-b-p > W-a-b-x ↔ p ≤ x) := by
  constructor
  · have h : p ≡ x + a [MOD a] := by
      change p % a = (x+a) % a
      simpa using residue
    have g : (W-b-p) + p ≡ (W-a-b-x) + (x+a) [MOD a] := by
      rw [show W-b-p+p = W-b by omega, show W-a-b-x+(x+a) = W-b by omega]
    exact h.add_right_cancel g
  · constructor
    · intro e
      by_contra h
      have le : x < p := by omega
      have d := (Nat.modEq_iff_dvd' le.le).mp residue.symm
      have := Nat.le_of_dvd (show 0 < p-x by omega) d
      omega
    · intro e
      omega

end PalletLoading.Cells
