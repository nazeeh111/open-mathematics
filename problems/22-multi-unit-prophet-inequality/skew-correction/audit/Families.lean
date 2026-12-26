import Prophet58.SkewCount

/-! Partition the finite reduction into the domains of the two cost calculations.
The arithmetic in a local cost certificate is outside this file. -/
namespace Prophet58.Skew.Audit
open Finset Dilation

theorem small_budget : (List.range 16).all (fun k => decide (k < 5 ∨ budget k ≤ 5900)) =
    true := by
  unfold budget
  decide +kernel

attribute [local irreducible] budget residual
set_option maxHeartbeats 1500000
variable {k m : ℕ}

theorem upper (h : remaining k m) (hm : 3001 ≤ m) : k ≤ 789 := by
  by_contra! hk
  have w := h.2.2.2.2.2.1
  nlinarith only [hk,hm,w]

/-- The part above the rectangular tests, with an additional cutoff on capacity. -/
def wide (c : ℕ) : Finset (Σ _k : ℕ, ℕ) :=
  (range (2^10)).sigma fun i => if c ≤ i then Icc 3001 (ceilingM i) else ∅

attribute [local irreducible] wide

theorem mem_wide {c : ℕ} (hc : 5 ≤ c) :
    (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ wide c ↔ remaining k m ∧ 3001 ≤ m ∧ c ≤ k := by
  rw [wide,mem_sigma,mem_range,show (2:ℕ)^10=1024 by decide]
  change (k < 1024 ∧ m ∈ (if c ≤ k then Icc 3001 (ceilingM k) else ∅)) ↔ _
  constructor
  · rintro ⟨hk,h⟩
    split at h
    next g =>
      rw [mem_Icc] at h
      have b := ceiling_iff (show 5 ≤ k by omega) (show 18 ≤ m by omega)
      obtain ⟨u,v,w⟩ := b.mp h.2
      exact ⟨⟨by omega,u,by omega,by omega,Or.inl (by omega),v,w⟩,h.1,g⟩
    next => simp at h
  rintro ⟨h,b,d⟩
  have t := upper h b
  rw [if_pos d,mem_Icc,ceiling_iff h.2.2.1 h.1]
  exact ⟨by omega,b,h.2.1,h.2.2.2.2.2⟩

def rectangles := residual \ wide 16
def strips := wide 16 \ wide 721
def boxes := wide 721

theorem rectangle_iff :
    (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ rectangles ↔
    remaining k m ∧ (m ≤ 3000 ∨ (k ≤ 15 ∧ m ≤ 6000)) := by
  rw [rectangles,mem_sdiff,mem_residual,mem_wide (by decide : 5 ≤ 16)]
  constructor
  · rintro ⟨h,d⟩
    refine ⟨h,?_⟩
    by_cases e : k < 16
    · have s := small_budget
      simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at s
      have g := s k e
      obtain ⟨_,_,p,_,_,_,q⟩ := h
      omega
    exact Or.inl (by by_contra! a; exact d ⟨h,a,by omega⟩)
  rintro ⟨h,t⟩
  exact ⟨h,fun ⟨_,a,b⟩ => by omega⟩

theorem strip_iff :
    (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ strips ↔
    remaining k m ∧ 3001 ≤ m ∧ 16 ≤ k ∧ k ≤ 720 := by
  rw [strips,mem_sdiff,mem_wide (by decide : 5 ≤ 16),mem_wide (by decide : 5 ≤ 721)]
  constructor
  · rintro ⟨⟨h,a,b⟩,d⟩
    exact ⟨h,a,b,by by_contra! e; exact d ⟨h,a,e⟩⟩
  rintro ⟨h,a,b,t⟩
  exact ⟨⟨h,a,b⟩,fun ⟨_,_,d⟩ => by omega⟩

theorem box_iff :
    (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ boxes ↔ remaining k m ∧ 3001 ≤ m ∧ 721 ≤ k :=
  mem_wide (by decide : 5 ≤ 721)

/-- Row 41 of bands.txt contains this whole part. Both bounds on the rate are strict. -/
theorem box_bounds (h : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ boxes) :
    k ≤ 789 ∧ m ≤ 4694 ∧ 576*(k+m) < k*m ∧ k*m < 625*(k+m) ∧
    k+m < 8*k ∧ 4*k < k+m := by
  obtain ⟨g,a,b⟩ := box_iff.mp h
  have w := g.2.2.2.2.2.1
  have u := upper g a
  have v : m ≤ 4694 := by
    by_contra! t
    nlinarith only [b,t,w]
  exact ⟨u,v,by nlinarith only [a,b],w,by omega,by omega⟩

theorem cover : residual = rectangles ∪ strips ∪ boxes := by
  ext ⟨i,j⟩
  rw [rectangles,strips,boxes,mem_union,mem_union,mem_sdiff,mem_sdiff,mem_residual,
    mem_wide (by decide : 5 ≤ 16),mem_wide (by decide : 5 ≤ 721)]
  constructor
  · intro h
    by_cases a : 3001 ≤ j ∧ 16 ≤ i
    · by_cases b : 721 ≤ i
      · exact Or.inr ⟨h,a.1,b⟩
      exact Or.inl (Or.inr ⟨⟨h,a⟩,fun u => b u.2.2⟩)
    exact Or.inl (Or.inl ⟨h,fun u => a u.2⟩)
  rintro ((h | h) | h)
  · exact h.1
  · exact h.1.1
  · exact h.1

def lengthAt (c i : ℕ) := if c ≤ i then ceilingM i+1-3001 else 0

def total (c : ℕ) : ℕ → ℕ → ℕ
  | 0, i => lengthAt c i
  | n+1, i => total c n (2*i) + total c n (2*i+1)

theorem total_eq (c n k : ℕ) :
    total c n k = ∑ i ∈ range (2^n), lengthAt c (k*2^n+i) := by
  induction n generalizing k with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,ih,pow_succ,mul_two,sum_range_add]
    congr 1
    · refine sum_congr rfl (fun i _ => ?_)
      congr 1
      ring
    · refine sum_congr rfl (fun i _ => ?_)
      congr 1
      ring

theorem card_wide (c : ℕ) : (wide c).card = total c 10 0 := by
  rw [wide,card_sigma,total_eq]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [zero_mul,zero_add,lengthAt]
  split
  · exact Nat.card_Icc _ _
  · exact card_empty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem totals : total 16 10 0 = 7964805 ∧ total 721 10 0 = 48507 := by
  decide +kernel

theorem counts :
    rectangles.card = 4778733 ∧ strips.card = 7916298 ∧ boxes.card = 48507 := by
  have s : wide 16 ⊆ residual := by
    rintro ⟨i,j⟩ h
    exact mem_residual.mpr ((mem_wide (by decide : 5 ≤ 16)).mp h).1
  have t : wide 721 ⊆ wide 16 := by
    rintro ⟨i,j⟩ h
    obtain ⟨a,b,c⟩ := box_iff.mp h
    exact (mem_wide (by decide : 5 ≤ 16)).mpr ⟨a,b,by omega⟩
  rw [rectangles,strips,boxes,card_sdiff s,card_sdiff t,
    card_residual,card_wide,card_wide,totals.1,totals.2]
  decide

#print axioms Prophet58.Skew.Audit.rectangle_iff
#print axioms Prophet58.Skew.Audit.strip_iff
#print axioms Prophet58.Skew.Audit.box_iff
#print axioms Prophet58.Skew.Audit.box_bounds
#print axioms Prophet58.Skew.Audit.cover
#print axioms Prophet58.Skew.Audit.counts
end Prophet58.Skew.Audit
