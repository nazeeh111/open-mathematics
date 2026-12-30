import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An exact cover of minimum average cost from a constant-multiplicity
cover by intervals. The ordered set of sites can have arbitrary gaps. -/

namespace PalletLoading.Central.Cuts
open Finset
variable {I : Type}

/-- Grow a single layer from left to right. Each interval chosen has
already met a site. If nothing chosen covers the new last site, some
interval starts there since the multiplicity has not changed. -/
theorem one_cover [DecidableEq I] (s : Finset I) (P : Finset ℕ) (E : I → ℕ → Prop)
    [∀ i x, Decidable (E i x)] (n : ℕ) (pos : 0<n)
    (hits : ∀ x∈P, (s.filter (fun i => E i x)).card=n)
    (convex : ∀ i∈s, ∀ x∈P, ∀ y∈P, ∀ z∈P, x≤y → y≤z → E i x → E i z → E i y) :
    ∃ t⊆s, (∀ x∈P, (t.filter (fun i => E i x)).card=1) ∧
      (∀ i∈t, ∃ x∈P, E i x) := by
  induction P using Finset.induction_on_max with
  | h0 => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | step z P lt ih =>
    have atZ := mem_insert_self z P
    have inc : P ⊆ insert z P := subset_insert _ _
    have nz : (s.filter (fun i => E i z)).Nonempty :=
      card_pos.mp ((hits z atZ).symm ▸ pos)
    rcases P.eq_empty_or_nonempty with empty|hne
    · subst P
      obtain ⟨i,h⟩ := nz
      obtain ⟨si,ei⟩ := mem_filter.mp h
      refine ⟨{i},singleton_subset_iff.mpr si,?_,by simp [ei]⟩
      intro x hx
      have e : x=z := by simpa using hx
      subst x
      change ((insert i (∅:Finset I)).filter (fun j => E j z)).card=1
      rw [filter_insert,if_pos ei,filter_empty]
      exact card_singleton _
    obtain ⟨t,sub,ok,live⟩ := ih (fun x hx => hits x (inc hx))
      (fun i hi x hx y hy w hw => convex i hi x (inc hx) y (inc hy) w (inc hw))
    let y := P.max' hne
    have hy : y∈P := P.max'_mem hne
    have back (i : I) (si : i∈s) (x : ℕ) (hx : x∈P) (ex : E i x) (ez : E i z) : E i y :=
      convex i si x (inc hx) y (inc hy) z atZ (P.le_max' x hx) (lt _ hy).le ex ez
    have prev : (t.filter (fun i => E i z)) ⊆ t.filter (fun i => E i y) := by
      intro i hi
      obtain ⟨ti,ez⟩ := mem_filter.mp hi
      obtain ⟨x,hx,ex⟩ := live i ti
      exact mem_filter.mpr ⟨ti,back i (sub ti) x hx ex ez⟩
    by_cases hit : (t.filter (fun i => E i z)).Nonempty
    · have unique : (t.filter (fun i => E i z)).card=1 :=
        le_antisymm ((card_le_card prev).trans (ok y hy).le) (card_pos.mpr hit)
      refine ⟨t,sub,?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|old
        · exact unique
        · exact ok x old
      · intro i hi
        obtain ⟨x,hx,ex⟩ := live i hi
        exact ⟨x,inc hx,ex⟩
    have lost : (t.filter (fun i => E i z)).card=0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hit)
    have next : ∃ i∈s, E i z ∧ ¬E i y := by
      apply Classical.byContradiction
      intro no
      have cover : (s.filter (fun i => E i z)) ⊆ s.filter (fun i => E i y) := by
        intro i hi
        obtain ⟨si,ez⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨si,Classical.byContradiction fun bad => no ⟨i,si,ez,bad⟩⟩
      have same := eq_of_subset_of_card_le cover ((hits y (inc hy)).trans (hits z atZ).symm).le
      obtain ⟨i,hi⟩ := card_pos.mp ((ok y hy).symm ▸ Nat.zero_lt_one)
      obtain ⟨ti,ey⟩ := mem_filter.mp hi
      have hz : i∈s.filter (fun j => E j z) := same.symm ▸ mem_filter.mpr ⟨sub ti,ey⟩
      exact hit ⟨i,mem_filter.mpr ⟨ti,(mem_filter.mp hz).2⟩⟩
    obtain ⟨i,si,ez,ey⟩ := next
    have fresh (x : ℕ) (hx : x∈P) : ¬E i x := fun ex => ey (back i si x hx ex ez)
    have new : i∉t.filter (fun j => E j z) := fun h => hit ⟨i,h⟩
    refine ⟨insert i t,insert_subset si sub,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · rw [filter_insert,if_pos ez,card_insert_of_not_mem new,lost]
      · rw [filter_insert,if_neg (fresh x hx),ok x hx]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨z,atZ,ez⟩
      · obtain ⟨x,hx,ex⟩ := live j hj
        exact ⟨x,inc hx,ex⟩

/-- There is a full layer of cost at most one nth of the total.
Peel one layer and then keep the cheaper of it and the recursively
chosen layer on the remaining intervals. -/
theorem cheap_cover [DecidableEq I] (s : Finset I) (P : Finset ℕ) (E : I → ℕ → Prop)
    [∀ i x, Decidable (E i x)] (cost : I → ℕ) (n : ℕ) (pos : 0<n)
    (hits : ∀ x∈P, (s.filter (fun i => E i x)).card=n)
    (convex : ∀ i∈s, ∀ x∈P, ∀ y∈P, ∀ z∈P, x≤y → y≤z → E i x → E i z → E i y) :
    ∃ t⊆s, (∀ x∈P, (t.filter (fun i => E i x)).card=1) ∧
      n*(∑ i∈t,cost i) ≤ ∑ i∈s,cost i := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,sub,ok,_⟩ := one_cover s P E _ pos hits convex
    have sum := sum_sdiff sub (f:=cost)
    by_cases enough : (n+1)*(∑ i∈t,cost i) ≤ ∑ i∈s,cost i
    · exact ⟨t,sub,ok,enough⟩
    rw [Nat.add_mul,one_mul] at enough
    have nonzero : 0<n := by
      by_contra! h
      rw [show n=0 by omega, Nat.zero_mul] at enough
      omega
    have rest (x : ℕ) (hx : x∈P) :
        ((s \ t).filter (fun i => E i x)).card=n := by
      have split : (s \ t).filter (fun i => E i x) =
          (s.filter (fun i => E i x)) \ (t.filter (fun i => E i x)) := by
        ext i
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,fun bad => h.1.2 bad.1⟩,
          fun h => ⟨⟨h.1.1,fun bad => h.2 ⟨bad,h.1.2⟩⟩,h.1.2⟩⟩
      have contain : (t.filter (fun i => E i x)) ⊆ s.filter (fun i => E i x) := by
        intro i hi
        exact mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
      rw [split,card_sdiff contain,hits x hx,ok x hx,Nat.add_sub_cancel]
    obtain ⟨r,rs,yes,cheap⟩ :=
      ih (s \ t) nonzero rest (fun i hi => convex i (mem_sdiff.mp hi).1)
    have smaller : (∑ i∈r,cost i) ≤ ∑ i∈t,cost i := by
      apply Nat.le_of_not_lt
      intro bad
      have g := Nat.mul_le_mul_left n (le_of_lt bad)
      omega
    refine ⟨r,fun _ hi => (mem_sdiff.mp (rs hi)).1,yes,?_⟩
    rw [Nat.add_mul,one_mul]
    omega

/-- A penalty enforces avoidance without losing the cost estimate.
If b of the original intervals are forbidden, replace the cost of
each forbidden interval by one plus the sum of the allowed costs,
and multiply each allowed cost by n-b. -/
theorem cheap_avoiding [DecidableEq I] (s : Finset I) (P : Finset ℕ)
    (E : I → ℕ → Prop) [∀ i x, Decidable (E i x)]
    (bad : I → Prop) [DecidablePred bad] (cost : I → ℕ) (n : ℕ)
    (bd : (s.filter bad).card < n)
    (hits : ∀ x∈P, (s.filter (fun i => E i x)).card=n)
    (convex : ∀ i∈s, ∀ x∈P, ∀ y∈P, ∀ z∈P, x≤y → y≤z → E i x → E i z → E i y) :
    ∃ t⊆s, (∀ x∈P, (t.filter (fun i => E i x)).card=1) ∧
      (∀ i∈t, ¬bad i) ∧
      (n-(s.filter bad).card)*(∑ i∈t,cost i) ≤ ∑ i∈s.filter (fun i => ¬bad i),cost i := by
  let b := (s.filter bad).card
  let C := ∑ i∈s.filter (fun i => ¬bad i),cost i
  let price (i : I) := (if bad i then C+1 else 0) +
    (if ¬bad i then (n-b)*cost i else 0)
  have low : b<n := bd
  have sum : (∑ i∈s,price i) = n*C+b := by
    unfold price
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum]
    change b*(C+1)+(n-b)*C=n*C+b
    have eq : (n-b)*C+b*C=n*C := by
      rw [← Nat.add_mul,Nat.sub_add_cancel low.le]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨t,inside,once,cheap⟩ := cheap_cover s P E price n (by omega) hits convex
  rw [sum] at cheap
  have small : (∑ i∈t,price i) ≤ C := by
    apply Nat.le_of_not_lt
    intro badPrice
    have bound : n*(C+1)≤n*(∑ i∈t,price i) := Nat.mul_le_mul_left _ badPrice
    rw [Nat.mul_add,Nat.mul_one] at bound
    omega
  have allowed (i : I) (hi : i∈t) : ¬bad i := by
    intro forbidden
    have weight : price i=C+1 := by simp [price,forbidden]
    have estimate : price i≤C :=
      (single_le_sum (f:=price) (fun _ _ => Nat.zero_le _) hi).trans small
    omega
  refine ⟨t,inside,once,allowed,?_⟩
  have eq : (∑ i∈t,price i) = (n-b)*(∑ i∈t,cost i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by simp [price,allowed i hi]
  exact eq ▸ small

#print axioms one_cover
#print axioms cheap_cover
#print axioms cheap_avoiding
end PalletLoading.Central.Cuts
