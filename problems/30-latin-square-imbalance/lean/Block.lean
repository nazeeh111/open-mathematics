import LeastResidue

/-! # Counting hits at the end of an interval

For a chosen short multiple cq = e modulo n+1, label a hit x with
y = cx mod (n+1) by (qy-ex)/(n+1), subtracting one when e is negative.
These labels are distinct on the final block of q arguments.
-/

namespace Balance.Interval
open Finset
variable {n c B q b : ℕ}

def hits (n c b B : ℕ) := (Icc 1 B).filter fun x => value n c x ≤ b
def lastHits (n c b B q : ℕ) := (Ioc (B-q) B).filter fun x => value n c x ≤ b

private lemma offset {p t e z : ℤ} (hp : 0 < p) (ht : 0 ≤ t)
    (he : -p < e) (he' : e < p) (hz : t-e=p*z) :
    ∃ i : ℕ, p*i ≤ t ∧ p*i + (if e < 0 then p else 0) = t-e := by
  by_cases h : e < 0
  · have hpos : 1 ≤ z := by
      by_contra! h₁
      have := mul_nonpos_of_nonneg_of_nonpos hp.le (by omega : z ≤ 0)
      omega
    refine ⟨(z-1).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), if_pos h, mul_sub, mul_one]
    omega
  · have hpos : 0 ≤ z := by
      by_contra! h₁
      have h₂ := mul_le_mul_of_nonneg_left (by omega : z ≤ -1) hp.le
      rw [mul_neg, mul_one] at h₂
      omega
    refine ⟨z.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hpos, if_neg h]
    omega

namespace Closest
variable (h : Closest n c B q)
include h

lemma signed : ∃ e : ℤ, |e| = (near n c q : ℤ) ∧
    (c:ℤ)*q ≡ e [ZMOD (↑(n+1 : ℕ) : ℤ)] := by
  have hpos := h.nonzero
  have ht := Fold.r_signed (↑(n+1 : ℕ)) ((c:ℤ)*q)
  rw [← near_eq] at ht
  rcases ht with hx|hx
  · exact ⟨_, abs_of_nonneg (by omega), hx⟩
  exact ⟨_, by rw [abs_neg, abs_of_nonneg (by omega)], hx⟩

private lemma one_label {e : ℤ} (he : |e| = (near n c q : ℤ))
    (he' : (c:ℤ)*q ≡ e [ZMOD (↑(n+1 : ℕ) : ℤ)])
    {x : ℕ} (hx : x ∈ lastHits n c b B q) :
    ∃ i : ℕ, i ≤ q*b/(n+1) ∧
      (↑(n+1:ℕ) : ℤ)*i + (if e < 0 then (↑(n+1:ℕ) : ℤ) else 0) =
        (q:ℤ)*value n c x - e*x := by
  simp only [lastHits, mem_filter, mem_Ioc] at hx
  have hq := h.pos
  have hv := value_eq n c x
  have hm : (q:ℤ)*value n c x ≡ e*x [ZMOD (↑(n+1:ℕ) : ℤ)] := by
    refine (hv.mul_left q).trans ?_
    rw [← mul_assoc, mul_comm (q:ℤ) c]
    exact he'.mul_right _
  have hd : (↑(n+1:ℕ) : ℤ) ∣ (q:ℤ)*value n c x - e*x :=
    Int.modEq_iff_dvd.mp hm.symm
  obtain ⟨z,hz⟩ := hd
  have hh : |e*x| < (↑(n+1:ℕ) : ℤ) := by
    rw [abs_mul, he, abs_of_nonneg (by omega : (0:ℤ) ≤ x), mul_comm]
    have hu : x * near n c q ≤ n := (Nat.mul_le_mul_right _ hx.1.2).trans h.small
    exact_mod_cast Nat.lt_succ_of_le hu
  have hp : (0:ℤ) < (↑(n+1:ℕ) : ℤ) := by omega
  rw [abs_lt] at hh
  obtain ⟨i,hi,hi'⟩ := offset hp (by exact_mod_cast Nat.zero_le (q * value n c x))
    hh.1 hh.2 hz
  have hf : (e*x < 0) ↔ e < 0 := by
    have hx' : 0 < (x:ℤ) := by omega
    constructor
    · intro hlt
      by_contra! hg
      exact (not_lt_of_ge (mul_nonneg hg hx'.le)) hlt
    · exact fun hi => mul_neg_of_neg_of_pos hi hx'
  rw [if_congr hf rfl rfl] at hi'
  refine ⟨i, ?_, hi'⟩
  have hu : (n+1)*i ≤ q * value n c x := by exact_mod_cast hi
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm i]
  exact hu.trans (Nat.mul_le_mul_left q hx.2)

theorem last_card (b : ℕ) :
    #(lastHits n c b B q) ≤ q*b/(n+1) + 1 := by
  obtain ⟨e,he,he'⟩ := h.signed
  let S := lastHits n c b B q
  have hchoose (x : ℕ) : ∃ i : ℕ, x ∈ S → i ≤ q*b/(n+1) ∧
      (↑(n+1:ℕ) : ℤ)*i + (if e < 0 then (↑(n+1:ℕ) : ℤ) else 0) =
        (q:ℤ)*value n c x - e*x := by
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := h.one_label he he' hx
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun ht => (hx ht).elim⟩
  let f := fun x => Classical.choose (hchoose x)
  have hf := fun x => Classical.choose_spec (hchoose x)
  change ∀ x, x ∈ S → f x ≤ q*b/(n+1) ∧ (↑(n+1:ℕ) : ℤ)*f x + (if e < 0 then (↑(n+1:ℕ) : ℤ) else 0) = (q:ℤ)*value n c x - e*x at hf
  suffices #S ≤ #(range (q*b/(n+1)+1)) by simpa [S] using this
  apply card_le_card_of_injOn f
  · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hf x hx).1)
  intro x hx y hy eq
  have ht := (hf x hx).2
  rw [eq, (hf y hy).2] at ht
  have ee : (q:ℤ)*((value n c x:ℤ)-value n c y) = e*((x:ℤ)-y) := by linarith
  have eabs := congrArg abs ee
  rw [abs_mul, abs_of_nonneg (by omega : (0:ℤ) ≤ q), abs_mul, he] at eabs
  change x ∈ S at hx
  change y ∈ S at hy
  simp only [S, lastHits, mem_filter, mem_Ioc] at hx hy
  by_contra hne
  have hq : 0 < (q:ℤ) := by have := h.pos; omega
  have hr : 0 < (near n c q:ℤ) := by have := h.nonzero; omega
  have hd := h.separate hx.1.2 hy.1.2 hne
    ((value_eq n c x).sub (value_eq n c y)).symm
  have hd' : |(x:ℤ)-y| < (q:ℤ) := by rw [abs_lt]; omega
  have hb := mul_le_mul_of_nonneg_left hd hq.le
  have ha := mul_lt_mul_of_pos_left hd' hr
  linarith

end Closest
end Balance.Interval
