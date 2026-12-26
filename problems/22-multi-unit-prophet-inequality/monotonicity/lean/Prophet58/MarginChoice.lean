import Prophet58.MarginAreas
import Prophet58.RegionCover

/-! The small capacity bands and the closed cells in the two continuous
parameters cover every remaining pair in the long-horizon comparison.
No limiting passage in the integer parameters is needed. -/
namespace Prophet58.Margin
noncomputable section
open Ledger Real

theorem wide {D a : ℝ} (hd : 24 ≤ D) (hu : D < 90)
    (ha : 0 < a) (ha' : a ≤ 1) (h : 3001*a ≤ D^2) :
    ∃ x ∈ controls areas, Wide D a x := by
  obtain ⟨_,_,h1⟩ := tests areas_ok
  let j := ⌊D⌋₊
  have hd0 : 0 ≤ D := by linarith only [hd]
  have l : (j:ℝ) ≤ D := Nat.floor_le hd0
  have u : D ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one D).le
  have lo : 24 ≤ j := Nat.le_floor (by norm_num;exact hd)
  have hi : j < 90 := by
    have t : ((j:ℝ)) < 90 := l.trans_lt hu
    exact_mod_cast t
  have q := h1 j lo hi
  apply reach_sound (p := 0) rfl l u (by simp; positivity)
  have w : (1000:ℝ)*min 3001 ((j+1:ℝ)^2) ≤ 3001*(reach j 0 (controls areas):ℝ) := by
    exact_mod_cast q
  have r : 3001*a ≤ min 3001 ((j+1:ℝ)^2) :=
    le_min (by linarith only [ha']) (h.trans (pow_le_pow_left₀ hd0 u 2))
  linarith only [w,r]

theorem capacity {k M : ℕ} (h1 : 721 ≤ k) (h2 : 3001 ≤ M)
    (test : k*M < 5329*(k+M)) :
    ∃ x ∈ controls areas, Wide (pointD k M) (pointA k M) x := by
  have hk : 0 < k := by omega
  have hm : 0 < M := by omega
  have h := budgets (k := 721) (M := 3001) (by decide) (by decide) h1 h2
  have e : 24 ≤ pointD 721 3001 := by
    unfold pointD
    rw [← sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    norm_num
  simp only [rowGap,Nat.cast_mul,Nat.cast_add] at h
  have l : 24 ≤ pointD k M := by
    unfold pointD at *
    linarith only [h,e]
  have t : pointD k M < 90 := by
    unfold pointD
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 90),div_lt_iff₀ (by positivity)]
    have ht : (k:ℝ)*M < 5329*(k+M:ℝ) := by exact_mod_cast test
    linarith only [ht,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) M]
  have a : 0 < pointA k M := by unfold pointA; positivity
  apply wide l t a
  · unfold pointA
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  · unfold pointD
    rw [Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_right (show (3001:ℝ) ≤ M by exact_mod_cast h2)
      a.le).trans (le_of_eq ?_)
    unfold pointA
    ring

theorem select_area (k M : ℕ) (hk : 5 ≤ k)
    (hd : 6001 ≤ M ∨ (16 ≤ k ∧ 3001 ≤ M)) (test : k*M < 5329*(k+M)) :
    ∃ r ∈ areas, Applicable k M r.left ∧ r.test = true := by
  obtain ⟨pass,low,_⟩ := tests areas_ok
  by_cases hs : k ≤ 720
  · obtain ⟨x,hx,h⟩ := low k hk hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    simp only [smallBand,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    obtain ⟨⟨⟨mode,l⟩,u⟩,m⟩ := h
    have hM : r.left.a ≤ M := by split at m <;> omega
    exact ⟨r,hr,Or.inl ⟨mode,l,u,hM⟩,pass _ hr⟩
  have hm : 3001 ≤ M := by omega
  obtain ⟨x,hx,h⟩ := capacity (show 721 ≤ k by omega) hm test
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  exact ⟨r,hr,Or.inr ⟨hm,h⟩,pass _ hr⟩

end
end Prophet58.Margin
