import Bands

/-!
# Repeated groups of consecutive ranks

The order of the groups and all within-group orderings may vary freely
among the selected symbols.
-/
namespace Balance.Partition
open Finset Frame
variable {n b m : ℕ}

def InBlocks (P : Layout n) (f : Fin n → Fin b) (m : ℕ) (s : Fin n) : Prop :=
  ∀ i k, f i = f k ↔ (P.pos i s).val / m = (P.pos k s).val / m

private lemma split_block (P : Layout n) (f : Fin n → Fin b)
    (hm : 0 < m) (hf : ∀ a, #{i | f i = a} = m)
    (s : Fin n) (hs : InBlocks P f m s) (j : ℕ) (hj : j < n) :
    (∑ a, tally P f s j a * ((m:ℤ)-tally P f s j a)) =
      (j%m:ℕ) * ((m:ℤ)-(j%m:ℕ)) := by
  obtain ⟨r,hr⟩ := (P.col s).2 ⟨j,hj⟩
  dsimp only at hr
  have he (i : Fin n) : f i = f r ↔ (P.pos i s).val / m = j / m := by
    rw [hs i r,hr]
  have ca (i : Fin n) :
      (if (P.pos i s).val < j then (if f i = f r then (1:ℤ) else 0) else 0) =
      (if (P.pos i s).val < j then (1:ℤ) else 0) -
      (if (P.pos i s).val < j / m * m then (1:ℤ) else 0) := by
    have h1 := Nat.div_mul_le_self j m
    have h2 : (P.pos i s).val < j / m * m ↔ (P.pos i s).val / m < j / m :=
      (Nat.div_lt_iff_lt_mul hm).symm
    simp only [he]
    by_cases h : (P.pos i s).val < j
    · have hh : (P.pos i s).val / m ≤ j / m := Nat.div_le_div_right h.le
      split_ifs <;> omega
    · split_ifs <;> omega
  have tc : tally P f s j (f r) = (j%m:ℕ) := by
    simp only [tally,ca,sum_sub_distrib,before_card (P.col s) j hj.le,
      before_card (P.col s) (j/m*m) ((Nat.div_mul_le_self j m).trans hj.le)]
    have h : (j:ℤ) = (j%m:ℕ) + ((j/m*m:ℕ):ℤ) := by
      exact_mod_cast (Nat.mod_add_div' j m).symm
    omega
  have zeros (a : Fin b) (ha : a ≠ f r) :
      tally P f s j a * ((m:ℤ)-tally P f s j a) = 0 := by
    by_cases h : ∃ i, f i = a ∧ (P.pos i s).val < j
    · obtain ⟨i,hi,hij⟩ := h
      have hd : (P.pos i s).val / m < j / m := by
        have le : (P.pos i s).val / m ≤ j / m := Nat.div_le_div_right hij.le
        exact lt_of_le_of_ne le (fun e => ha (hi.symm.trans ((he i).mpr e)))
      have eq (k : Fin n) : (if (P.pos k s).val < j then (if f k = a then (1:ℤ) else 0) else 0) =
          if f k = a then 1 else 0 := by
        by_cases h : f k = a
        · have z := (hs k i).mp (h.trans hi.symm)
          have y : (P.pos k s).val < j := by
            apply lt_of_not_ge
            intro hge
            have le' : j/m ≤ (P.pos k s).val / m := Nat.div_le_div_right hge
            omega
          rw [if_pos y]
        · simp [h]
      have ht : tally P f s j a = m := by simp [tally,eq,← sum_filter,hf a]
      rw [ht,sub_self,mul_zero]
    · have ht : tally P f s j a = 0 := by
        apply sum_eq_zero
        intro i _
        by_cases h' : (P.pos i s).val < j
        · simp [h',show f i ≠ a from fun e => h ⟨i,e,h'⟩]
        · simp [h']
      rw [ht,zero_mul]
  rw [sum_eq_single_of_mem (f r) (mem_univ _) (fun a _ ha => zeros a ha), tc]

lemma marked_cost (P : Layout n) (f : Fin n → Fin b) (hn : n = b*m)
    (hm : 0 < m) (hf : ∀ a, #{i | f i = a} = m)
    (s : Fin n) (hs : InBlocks P f m s) :
    6 * cost P f s = (n:ℤ)*b*((n:ℤ)^2-1-b*((m:ℤ)^2-1)) := by
  have he : (n:ℤ)=b*(m:ℤ) := by exact_mod_cast hn
  have eq (j : ℕ) (hj : j ∈ range n) :
      (∑ a, ((b:ℤ)*tally P f s j a-j)^2) =
        (b:ℤ)*(j*(n-(j:ℤ))) -
        (b:ℤ)^2*((j%m:ℕ)*(m-(j%m:ℕ) : ℤ)) := by
    have hh := split_block P f hm hf s hs j (mem_range.mp hj)
    have e (a : Fin b) : ((b:ℤ)*tally P f s j a-j)^2 =
        ((b:ℤ)^2*m-2*b*j)*tally P f s j a + (j:ℤ)^2 -
          (b:ℤ)^2 * (tally P f s j a * ((m:ℤ)-tally P f s j a)) := by ring
    simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,hh,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,count_all P f s j (mem_range.mp hj).le]
    rw [he]
    ring
  unfold cost
  rw [sum_congr rfl eq, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have er : (6:ℤ)*(∑ j ∈ range n, (m:ℤ)*(j%m:ℕ)*(m-(j%m:ℕ):ℤ)) =
      (n:ℤ)*m*((m:ℤ)^2-1) := by
    rw [show n = m*b by rw [hn,Nat.mul_comm],Nat.cast_mul]
    exact round_total m b
  have em : 6 * ((m:ℤ) * ∑ j ∈ range n, (j%m:ℕ)*(m-(j%m:ℕ) : ℤ)) =
      (n:ℤ)*m*((m:ℤ)^2-1) := by
    rw [mul_sum]
    simp only [mul_assoc] at er ⊢
    exact er
  apply mul_left_cancel₀ (by omega : (m:ℤ) ≠ 0)
  linarith only [congrArg (fun x => (m:ℤ)*b*x) (saw n),
    congrArg (fun x => (b:ℤ)^2*x) em]

theorem repeated_blocks (P : Layout n) (f : Fin n → Fin b) (hb : 0 < b)
    (hm : 0 < m) (hn : n = b*m) (hf : ∀ a, #{i | f i = a} = m)
    (S : Finset (Fin n)) (hs : ∀ s ∈ S, InBlocks P f m s) :
    (n:ℤ)*(m-1)*(b-1)*((S.card:ℤ)*(m+1)-n) ≤ P.triple := by
  have h := selected_cost P f (fun a => by rw [hf a, hn]) hn S
  have he : 6*(∑ s ∈ S, cost P f s) =
      S.card * ((n:ℤ)*b*((n:ℤ)^2-1-b*((m:ℤ)^2-1))) := by
    rw [mul_sum]
    rw [sum_congr rfl (fun s h => marked_cost P f hn hm hf s (hs s h)), sum_const, nsmul_eq_mul]
  rw [he] at h
  have hcast : (n:ℤ)=b*(m:ℤ) := by exact_mod_cast hn
  rw [hcast] at h ⊢
  apply le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < (b:ℤ)) 2)
  linarith only [h]

end Balance.Partition
