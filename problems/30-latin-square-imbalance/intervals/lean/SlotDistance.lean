import Slots

/-!
# Exact distances after the slot lift

The last slot may have a different width. Distinct slots have
a fixed order within a class, even when a row changes bundles.
-/
namespace Balance.Groups.Slots
open Finset
variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (S : Slots n ι κ)

def mid (start : κ → ℕ) (k : κ) : ℤ := 2*(start k:ℤ) + S.width k - 1

def pairScore (start : κ → ℕ) (i j : Fin n) : ℤ :=
  ∑ v, (size S.c v:ℤ) * |S.mid start (S.atSlot i v)-S.mid start (S.atSlot j v)|

theorem distances (start : κ → ℕ)
    (loc : ∀ v : Fin n, v.val = start (S.decode v).1 + (S.decode v).2.val)
    (sep : ∀ k l, k ≠ l → start k+S.width k ≤ start l ∨ start l+S.width l ≤ start k) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      ∀ i j, (∀ u, S.atSlot i u ≠ S.atSlot j u) →
        2*(layoutOf hL).D i j = S.pairScore start i j := by
  obtain ⟨Q,slot,mean⟩ := S.realize_slots
  let ranks (i s : Fin n) : ℤ := (Q.pos i s).val
  let cls (u : ι) := univ.filter fun s => S.c s = u
  have bounds (i u) (s : Fin n) (hs : s ∈ cls u) :
      start (S.atSlot i u) ≤ (Q.pos i s).val ∧
      (Q.pos i s).val < start (S.atSlot i u) + S.width (S.atSlot i u) := by
    rw [← (mem_filter.mp hs).2,← slot]
    have t := loc (Q.pos i s)
    have a := (S.decode (Q.pos i s)).2.isLt
    omega
  have total (i u) : 2 * (∑ s ∈ cls u, ranks i s) =
      (size S.c u:ℤ)*S.mid start (S.atSlot i u) := by
    have h (s) (hs : s ∈ cls u) :
        2*ranks i s = S.localOffset (Q.pos i s) + S.mid start (S.atSlot i u) := by
      rw [← (mem_filter.mp hs).2,← slot]
      have := loc (Q.pos i s)
      unfold ranks localOffset offset mid
      omega
    rw [mul_sum, sum_congr rfl h, sum_add_distrib]
    unfold cls
    rw [mean,zero_add,sum_const,nsmul_eq_mul]
    rfl
  refine ⟨Q.square,Q.latin,fun i j good => ?_⟩
  simp only [Layout.D,Layout.recover]
  change 2*(∑ s, |ranks i s-ranks j s|) = _
  rw [← sum_fiberwise univ S.c (fun s => |ranks i s-ranks j s|),mul_sum]
  unfold pairScore
  refine sum_congr rfl fun u _ => ?_
  have ordered : (∀ s ∈ cls u, ranks i s ≤ ranks j s) ∨
      (∀ s ∈ cls u, ranks j s ≤ ranks i s) := by
    rcases sep _ _ (good u) with h|h
    · left
      intro s hs
      have := (bounds i u s hs).2
      have := (bounds j u s hs).1
      unfold ranks
      omega
    · right
      intro s hs
      have := (bounds j u s hs).2
      have := (bounds i u s hs).1
      unfold ranks
      omega
  change 2 * (∑ s ∈ cls u, |ranks i s-ranks j s|) = _
  rw [class_distance _ _ _ ordered]
  have eq (v : ℤ) : 2*|v| = |2*v| := by simp only [abs_eq_max_neg]; omega
  rw [eq,mul_sub,total,total,← mul_sub]
  rcases le_total 0 (S.mid start (S.atSlot i u) - S.mid start (S.atSlot j u)) with h|h
  · rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) h), abs_of_nonneg h]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h),
      abs_of_nonpos h, mul_neg]

variable {t : ℕ}

private lemma end_cost (m r : ℕ) (a b : Fin (t+1)) (ha : a ≠ b)
    (hm : 0 < m) (hr : 0 < r) :
    |(2*((m*a.val:ℕ):ℤ)+((if a=Fin.last t then r else m : ℕ):ℤ)-1) -
     (2*((m*b.val:ℕ):ℤ)+((if b=Fin.last t then r else m : ℕ):ℤ)-1)| =
       2*(m:ℤ)*|(a.val:ℤ)-b.val| +
        (if a=Fin.last t then (r:ℤ)-m else 0) +
        (if b=Fin.last t then (r:ℤ)-m else 0) := by
  have hne : a.val ≠ b.val := mt Fin.ext ha
  have tag (x : Fin (t+1)) : x = Fin.last t ↔ x.val=t := Fin.ext_iff
  simp only [tag]
  rcases lt_or_gt_of_ne hne with h|h
  · have h1 : a.val ≠ t := by omega
    have h2 : (m*a.val:ℤ) + m ≤ m*b.val := by
      exact_mod_cast (show m*a.val + m ≤ m*b.val by
        nlinarith [Nat.mul_le_mul_left m (show a.val+1 ≤ b.val by omega)])
    have h3 : (a.val:ℤ)-b.val ≤ 0 := by omega
    simp only [if_neg h1,Nat.cast_mul,abs_of_nonpos h3]
    split_ifs <;> rw [abs_of_nonpos (by omega)] <;> ring
  · have h1 : b.val ≠ t := by omega
    have h2 : (m*b.val:ℤ) + m ≤ m*a.val := by
      exact_mod_cast (show m*b.val + m ≤ m*a.val by
        nlinarith [Nat.mul_le_mul_left m (show b.val+1 ≤ a.val by omega)])
    have h3 : 0 ≤ (a.val:ℤ)-b.val := by omega
    simp only [if_neg h1,Nat.cast_mul,abs_of_nonneg h3]
    split_ifs <;> rw [abs_of_nonneg (by omega)] <;> ring


def slotDistance (U : Slots n ι (Fin (t+1))) (i j : Fin n) : ℤ :=
  ∑ u, (size U.c u:ℤ) * |((U.atSlot i u).val:ℤ)-(U.atSlot j u).val|

/-- The correction from the terminal slot before any rank exchanges. -/
theorem final_slot (U : Slots n ι (Fin (t+1))) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hw : ∀ k, U.width k = if k=Fin.last t then r else m)
    (loc : ∀ v : Fin n, v.val = m*(U.decode v).1.val+(U.decode v).2.val) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      ∀ i j, (∀ u, U.atSlot i u ≠ U.atSlot j u) →
        (layoutOf hL).D i j = (m:ℤ)*U.slotDistance i j+(r:ℤ)*(r-m) := by
  let base (k : Fin (t+1)) := m*k.val
  have gap (a b : Fin (t+1)) (h : a.val<b.val) : base a + U.width a ≤ base b := by
    have ha : a ≠ Fin.last t := by intro e; subst a; rw [Fin.val_last] at h; omega
    unfold base
    rw [hw,if_neg ha]
    nlinarith [Nat.mul_le_mul_left m (show a.val+1 ≤ b.val by omega)]
  have sep (a b) (h : a ≠ b) : base a + U.width a ≤ base b ∨ base b+U.width b≤base a := by
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from mt Fin.ext h) with h1|h1
    · exact Or.inl (gap _ _ h1)
    · exact Or.inr (gap _ _ h1)
  obtain ⟨L,hL,Q⟩ := U.distances base loc sep
  refine ⟨L,hL,?_⟩
  intro i j hj
  have cost (u) : |U.mid base (U.atSlot i u)-U.mid base (U.atSlot j u)| =
      2*(m:ℤ)*|((U.atSlot i u).val:ℤ)-(U.atSlot j u).val| +
        (if U.atSlot i u=Fin.last t then (r:ℤ)-m else 0) +
        (if U.atSlot j u=Fin.last t then (r:ℤ)-m else 0) := by
    unfold mid base
    rw [hw,hw]
    exact end_cost m r _ _ (hj u) hm hr
  have extra (a : Fin n) :
      ∑ u, (size U.c u:ℤ) * (if U.atSlot a u=Fin.last t then (r:ℤ)-m else 0) =
       (r:ℤ)*(r-m) := by
    have h := U.row a (Fin.last t)
    rw [hw,if_pos rfl] at h
    have cast : ∑ u, (if U.atSlot a u=Fin.last t then (size U.c u:ℤ) else 0) = r := by
      exact_mod_cast h
    calc
      _ = (∑ u, (if U.atSlot a u=Fin.last t then (size U.c u:ℤ) else 0)) * (r-m) := by
        rw [sum_mul]
        refine sum_congr rfl fun u _ => ?_
        split <;> simp
      _ = _ := by rw [cast]
  have f := Q i j hj
  unfold pairScore at f
  simp_rw [cost,mul_add,sum_add_distrib,extra] at f
  have h0 : (∑ u, (size U.c u:ℤ) *
        (2*(m:ℤ)*|((U.atSlot i u).val:ℤ)-(U.atSlot j u).val|)) =
          2*m*U.slotDistance i j := by
    unfold slotDistance
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [h0] at f
  linarith

end Balance.Groups.Slots
