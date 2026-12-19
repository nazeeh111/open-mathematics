import Direct.BandCounting

/-! Incidence accounting for shared physical coordinates. This bound includes all queried bits up to the recorded crossings. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {U : J → Finset I} {R : Finset J} {P : Finset I} {m q : ℕ}

def ind (U : Finset I) (x : I) := if x ∈ U then 1 else 0

omit [DecidableEq J] in
theorem mass_eq (U P : Finset I) :
    ∑ x ∈ P, ind U x = (P ∩ U).card := by
  have h : P ∩ U = P.filter fun i => i ∈ U := by ext; simp
  simp only [ind,h,card_filter]

omit [DecidableEq J] in
theorem common (P U V : Finset I) :
    ∑ x ∈ P, ind U x * ind V x ≤ (U ∩ V).card := by
  have e (x : I) : ind U x * ind V x = ind (U ∩ V) x := by
    by_cases i : x ∈ U <;> by_cases j : x ∈ V <;> simp [ind,i,j]
  simp_rw [e,mass_eq]
  exact card_le_card inter_subset_right

theorem view_sum (us : ∀ i ∈ R, (U i).card ≤ m)
    (cross : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → q * (U i ∩ U j).card ≤ m)
    (len : R.card ≤ q) {i : J} (hi : i ∈ R) :
    ∑ j ∈ R, (U i ∩ U j).card ≤ 2*m := by
  rw [← add_sum_erase _ _ hi,inter_self,two_mul]
  apply Nat.add_le_add (us i hi)
  have qq : 0 < q := lt_of_lt_of_le (card_pos.mpr ⟨i,hi⟩) len
  apply Nat.le_of_mul_le_mul_left _ qq
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ R.erase i, m := by
      apply sum_le_sum
      intro j hj
      exact cross i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    _ = (R.erase i).card * m := by simp
    _ ≤ _ := Nat.mul_le_mul_right m ((card_le_card (erase_subset _ _)).trans len)

omit [DecidableEq J] in
theorem row_square (P : Finset I) (R : Finset J) (U : J → Finset I) :
    ∑ x ∈ P, (∑ i ∈ R, ind (U i) x)^2 ≤
      ∑ i ∈ R, ∑ j ∈ R, (U i ∩ U j).card := by
  simp_rw [pow_two,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun j _ => common P (U i) (U j)

/-- Each distinct view charged at least a 1/64 fraction of its bits.
Even though views reuse storage, the union still pays a constant fraction. -/
theorem row_cost (us : ∀ i ∈ R, (U i).card ≤ m)
    (cross : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → q * (U i ∩ U j).card ≤ m)
    (len : R.card ≤ q)
    (hit : ∀ i ∈ R, m ≤ 64 * (P ∩ U i).card) :
    R.card*m ≤ 8192*P.card := by
  let a (x : I) := ∑ i ∈ R, ind (U i) x
  have l : R.card*m ≤ 64 * ∑ x ∈ P, a x := by
    unfold a
    rw [sum_comm,mul_sum]
    simp_rw [mass_eq]
    simpa using (sum_le_sum (s := R) hit)
  have b : ∑ x ∈ P, (a x)^2 ≤ R.card*(2*m) := by
    refine (row_square P R U).trans ?_
    simpa using (sum_le_sum (s := R) fun i h => view_sum us cross len h)
  have z (x : I) : 256*a x ≤ 16384 + (a x)^2 := by
    have e := sq_nonneg ((a x : ℤ)-128)
    have goal : (256:ℤ)*a x ≤ 16384 + (a x:ℤ)^2 := by linarith
    exact_mod_cast goal
  have g := sum_le_sum (s := P) (fun x _ => z x)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at g
  linarith only [g,b,l]

omit [DecidableEq J] in
theorem outside_next {S : ℕ → Finset I} (nested : Antitone S)
    (f : J → ℕ) (v : J → I) (e : ∀ i ∈ R, v i ∈ S (f i) \ S (f i + 1))
    (many : Set.InjOn f ↑R) : Set.InjOn v ↑R := by
  intro i hi j hj same
  have s := mem_sdiff.mp (e i hi)
  have t := mem_sdiff.mp (e j hj)
  apply many hi hj
  rcases lt_trichotomy (f i) (f j) with a|a|a
  · exact (s.2 (same.symm ▸ nested (show f i+1 ≤ f j from a) t.1)).elim
  · exact a
  exact (t.2 (same ▸ nested (show f j+1 ≤ f i from a) s.1)).elim

end Direct.Band
