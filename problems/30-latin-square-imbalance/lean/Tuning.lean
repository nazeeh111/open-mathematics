import Counting
import Compression

/-! # The omitted rank and the cost of the exceptional ratio -/

namespace Balance.Prime
open Finset Interval Fold
variable {n b : ℕ}

def bias (n b : ℕ) : ℤ := (n:ℤ)*(n+1) - 6*b*((n:ℤ)+1-b)

lemma tune (hn : 2 ≤ n) (he : n % 2 = 0) :
    ∃ b, 2*b ≤ n ∧ 0 ≤ bias n b ∧ bias n b < 6*((n:ℤ)+1) := by
  let s := (range (n+1)).filter fun i => 2*i ≤ n ∧ 0 ≤ bias n i
  have h0 : 0 ≤ bias n 0 := by
    unfold bias
    simp
  have hs : s.Nonempty := ⟨0,by simp [s,h0]⟩
  let b := s.max' hs
  have hb : b ∈ s := max'_mem _ _
  simp only [s, mem_filter, mem_range] at hb
  have hsmall : 2*b < n := by
    apply lt_of_not_ge
    intro h
    have e : (n:ℤ)=2*b := by omega
    have he' := hb.2.2
    unfold bias at he'
    rw [e] at he'
    have hb' : 1 ≤ (b:ℤ) := by omega
    nlinarith
  have hnext : bias n (b+1) < 0 := by
    apply lt_of_not_ge
    intro h
    have hmem : b+1 ∈ s := by
      simp only [s, mem_filter, mem_range]
      exact ⟨by omega,by omega,h⟩
    have hbad : b+1 ≤ b := le_max' _ _ hmem
    omega
  refine ⟨b,hb.2.1,hb.2.2,?_⟩
  unfold bias at *
  push_cast at hnext
  linarith [show (0:ℤ) ≤ b by omega]

lemma inside_hits (c : ℕ) (hb : b ≤ n) :
    (∑ x : Fin (n+1), inside b x * inside b (stretch (c:ℤ) x)) =
      (#(hits n c b b):ℤ) + 1 := by
  have h (x : Fin (n+1)) : (stretch (c:ℤ) x).val = value n c x.val := by
    apply Int.ofNat_inj.mp
    rw [stretch, residue_val, value, Int.natCast_emod, Nat.cast_mul]
  have one (x : Fin (n+1)) : inside b x * inside b (stretch (c:ℤ) x) =
      if x.val ≤ b ∧ value n c x.val ≤ b then (1:ℤ) else 0 := by
    unfold inside
    rw [h]
    split_ifs <;> simp <;> omega
  simp_rw [one]
  rw [Fin.sum_univ_eq_sum_range (fun x => if x ≤ b ∧ value n c x ≤ b then (1:ℤ) else 0),
    ← sum_filter]
  have he : ((range (n+1)).filter fun x => x ≤ b ∧ value n c x ≤ b) =
      insert 0 (hits n c b b) := by
    ext i
    simp only [hits, mem_filter, mem_range, mem_insert, mem_Icc]
    by_cases hi : i = 0
    · subst i
      simp [value]
    omega
  rw [he, sum_insert (by simp [hits])]
  simp [add_comm]

def allow (n b : ℕ) (c : Fin n) : ℤ :=
  6 + 6*(potential n (c.val+1) b:ℤ) + if c.val+1 = n then 3*(n:ℤ) else 0

lemma budget (hp : (n+1).Prime) (b : ℕ) :
    (∑ c : Fin n, allow n b c) ≤ 9*(n:ℤ)+12*(triples n:ℤ) := by
  have hn := hp.two_le
  let last : Fin n := ⟨n-1,by omega⟩
  have iff_last (i : Fin n) : i.val+1 = n ↔ i = last := by
    rw [Fin.ext_iff]
    change i.val+1 = n ↔ i.val = n-1
    omega
  have hsum : (∑ a : Fin n, (potential n (a.val+1) b:ℤ)) ≤ 2*(triples n:ℤ) := by
    exact_mod_cast potential_total hp b
  unfold allow
  simp_rw [iff_last]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, if_true]
  linarith

end Balance.Prime
