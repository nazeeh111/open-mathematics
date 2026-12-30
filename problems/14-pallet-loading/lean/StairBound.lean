import StairArea

/-! A numerical criterion forcing alternating strict changes in
the counts at the marked rows. The same criterion handles the
irregular pair of marked rows in the height-eight case. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset

structure Threshold (W d u v k l c A Z : ℕ) : Prop where
  hd : 0<d
  hu : 0<u
  hc : 0<c
  sum : u*k+v*l=(d+1)*W+u*c
  marked : l+Z=d*Z+A
  low : u*c+v*Z<W
  high : W<u*c+v*(Z+1)
  tight : W<u*(c+1)+v*A

variable {ι : Type} {W d u v k l c A Z K : ℕ} {S T : Finset ι} {B : ι → Band}

private theorem marked_low (p : Trace W d u v K l S T B)
    (sum : l+Z=d*Z+A)
    (cap : ∀ t ∈ range (height d), active T B (d+1) t≤Z)
    (t : ℕ) (h : t ∈ marks d) : A≤active T B (d+1) t := by
  have bound : (∑ j ∈ (marks d).erase t, active T B (d+1) j)≤
      ∑ _j ∈ (marks d).erase t, Z :=
    sum_le_sum fun i hi => cap i (marks_sub d (mem_of_mem_erase hi))
  rw [sum_const,smul_eq_mul] at bound
  have eq := card_erase_add_one h
  rw [mark_card] at eq
  have value := add_sum_erase (marks d) (active T B (d+1)) h
  rw [p.marked] at value
  linarith only [bound,sum,value,congrArg (fun x => x*Z) eq]

theorem Threshold.rows (a : Threshold W d u v k l c A Z)
    (p : Trace W d u v K l S T B) (enough : k≤K) :
    (∀ t ∈ marks d, active S B d t=c ∧ A≤active T B (d+1) t) ∧
    (∀ t ∈ range (height d), active T B (d+1) t≤Z) := by
  have hor (t) (h : t ∈ range (height d)) : c≤active S B d t := by
    apply Nat.le_of_mul_le_mul_left _ a.hu
    linarith only [a.sum,Nat.mul_le_mul_left u enough,p.cover a.hd t (mem_range.mp h)]
  have ver (t) (h : t ∈ range (height d)) : active T B (d+1) t≤Z := by
    apply le_of_not_gt
    intro bad
    exact (not_le.mpr a.high) ((Nat.add_le_add (Nat.mul_le_mul_left u (hor t h))
      (Nat.mul_le_mul_left v bad)).trans (p.capacity t))
  refine ⟨?_,ver⟩
  intro t h
  have ell := marked_low p a.marked ver t h
  refine ⟨le_antisymm ?_ (hor t (marks_sub d h)),ell⟩
  apply le_of_not_gt
  intro bad
  exact (not_le.mpr a.tight) ((Nat.add_le_add (Nat.mul_le_mul_left u bad)
    (Nat.mul_le_mul_left v ell)).trans (p.capacity t))

theorem Threshold.frontier (a : Threshold W d u v k l c A Z)
    (p : Trace W d u v K l S T B) : K≤k := by
  apply le_of_not_gt
  intro bad
  have h : tick d 0 ∈ marks d := mem_image_of_mem _ (mem_range.mpr a.hd)
  have cap := p.cover a.hd _ (mem_range.mp (marks_sub d h))
  rw [((a.rows p bad.le).1 _ h).1] at cap
  have := Nat.mul_lt_mul_of_pos_left bad a.hu
  linarith only [this,cap,a.sum]

theorem Threshold.pattern (a : Threshold W d u v k l c A Z)
    (p : Trace W d u v k l S T B) :
    (∀ t ∈ marks d, active S B d t=c ∧ A≤active T B (d+1) t) ∧
    (∀ t ∈ range (height d), t ∉ marks d → c<active S B d t ∧ active T B (d+1) t<A) := by
  obtain ⟨on,cap⟩ := a.rows p le_rfl
  refine ⟨on,?_⟩
  intro t h other
  have full := p.full a.sum (fun i hi => (on i hi).1) h other
  have extra : c<active S B d t := by
    apply lt_of_not_ge
    intro bad
    exact (not_le.mpr a.low) (full.ge.trans
      (Nat.add_le_add (Nat.mul_le_mul_left u bad) (Nat.mul_le_mul_left v (cap t h))))
  refine ⟨extra,?_⟩
  apply lt_of_not_ge
  intro bad
  exact (not_le.mpr a.tight) ((Nat.add_le_add (Nat.mul_le_mul_left u extra)
    (Nat.mul_le_mul_left v bad)).trans_eq full)

theorem Threshold.changes (a : Threshold W d u v k l c A Z)
    (p : Trace W d u v k l S T B) : Changes d S T B := by
  obtain ⟨on,off⟩ := a.pattern p
  have middle (i) (hi : i<d) := on (tick d i) (mem_image_of_mem _ (mem_range.mpr hi))
  have left (i) (hi : i<d) := off _ (adjacent a.hd hi).1 (adjacent a.hd hi).2.1
  have right (i) (hi : i<d) := off _ (adjacent a.hd hi).2.2.1 (adjacent a.hd hi).2.2.2
  have first := (middle 0 a.hd).1
  rw [show tick d 0=d by simp [tick_value]] at first
  exact ⟨fun i hi => (middle i hi).1.trans_lt (left i hi).1,
    fun i hi => (middle i hi).1.trans_lt (right i hi).1,
    first.symm ▸ a.hc,
    fun i hi => (left i hi).2.trans_le (middle i hi).2,
    fun i hi => (right i hi).2.trans_le (middle i hi).2⟩

theorem Threshold.minimum {n : ℕ} {S T : Finset (Fin n)} {B : Fin n → Band}
    (a : Threshold W d u v k l c A Z) (p : Trace W d u v k l S T B) :
    3*d+2≤n := (a.changes p).minimum a.hd p.separate

#print axioms Threshold.frontier
#print axioms Threshold.pattern
#print axioms Threshold.minimum
end PalletLoading.Support.Sampling.Profile.Stairs
