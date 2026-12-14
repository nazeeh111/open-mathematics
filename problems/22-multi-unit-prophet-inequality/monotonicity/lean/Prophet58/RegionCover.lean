import Prophet58.RegionData
import Prophet58.LedgerMath
import Mathlib.Algebra.Order.Floor.Semiring

namespace Prophet58.Ledger
noncomputable section
open Real

def Wide (D a : ℝ) (x : Band) : Prop :=
  x.large = true ∧ (x.l:ℝ) ≤ D ∧ (x.h=0 ∨ D ≤ x.h) ∧
  (x.a:ℝ) ≤ 1000*a ∧ 1000*a ≤ x.b

theorem reach_sound {j p : ℕ} {s D a : ℝ} {xs : List Band}
    (he : s = 1000*a) (hl : (j:ℝ) ≤ D) (hu : D ≤ (j:ℝ)+1)
    (hp : (p:ℝ) < s) (h : s ≤ (reach j p xs:ℝ)) :
    ∃ x ∈ xs, Wide D a x := by
  induction xs generalizing p with
  | nil => exact False.elim (not_le.mpr hp h)
  | cons x xs ih =>
    rw [reach] at h
    by_cases hc : connects j p x
    · rw [if_pos hc] at h
      by_cases top : s ≤ x.b
      · simp only [connects,Bool.and_eq_true,decide_eq_true_eq] at hc
        obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hc
        have up : (j:ℝ)+1 ≤ x.h := by exact_mod_cast h₃
        rw [he] at hp top
        exact ⟨x,List.mem_cons_self,h₁,(Nat.cast_le.mpr h₂).trans hl,Or.inr (hu.trans up),
          (Nat.cast_le.mpr h₄).trans hp.le,top⟩
      have lt : ((max p x.b:ℕ):ℝ) < s := by
        rw [Nat.cast_max]
        exact max_lt hp (lt_of_not_ge top)
      obtain ⟨y,hy,g⟩ := ih lt h
      exact ⟨y,List.mem_cons_of_mem _ hy,g⟩
    · rw [if_neg hc] at h
      obtain ⟨y,hy,g⟩ := ih hp h
      exact ⟨y,List.mem_cons_of_mem _ hy,g⟩

theorem wide_coverage {D a : ℝ} (hd : 24 ≤ D) (ha : 0 < a) (ha' : a ≤ 1)
    (domain : 3001*a ≤ D^2) : ∃ x ∈ regions, Wide D a x := by
  obtain ⟨_,_,h1,h2⟩ := band_tests checked_regions
  by_cases large : 90 ≤ D
  · obtain ⟨x,hx,h⟩ := h2
    simp only [unlimited,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨u,v⟩,w⟩,p⟩,q⟩ := h
    refine ⟨x,hx,u,?_,Or.inl w,?_,?_⟩
    · rw [v]; norm_num; exact large
    · rw [p,Nat.cast_zero]; positivity
    · rw [q]; norm_num; linarith
  let j := ⌊D⌋₊
  have hd0 : 0 ≤ D := by linarith
  have l : (j:ℝ) ≤ D := Nat.floor_le hd0
  have u : D ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one D).le
  have lo : 24 ≤ j := (Nat.le_floor (by norm_num; exact hd))
  have hi : j < 90 := by
    have e : (j:ℝ)<90 := by linarith
    exact_mod_cast e
  have q := h1 j lo hi
  apply reach_sound (p := 0) rfl l u (by simp; positivity)
  have w : (1000:ℝ)*min 3001 ((j+1:ℝ)^2) ≤ 3001*(reach j 0 regions:ℝ) := by
    exact_mod_cast q
  have r : 3001*a ≤ min 3001 ((j+1:ℝ)^2) := by
    exact le_min (by linarith only [ha']) (domain.trans (pow_le_pow_left₀ hd0 u 2))
  linarith only [w,r]

def pointD (k M : ℕ) := √((k:ℝ)*M/((k:ℝ)+M))
def pointA (k M : ℕ) := (k:ℝ)/((k:ℝ)+M)

theorem large_point {k M : ℕ} (h1 : 721 ≤ k) (h2 : 3001 ≤ M) :
    ∃ x ∈ regions, Wide (pointD k M) (pointA k M) x := by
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
  have a : 0 < pointA k M := by unfold pointA; positivity
  apply wide_coverage l a
  · unfold pointA
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  · unfold pointD
    rw [Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_right (show (3001:ℝ) ≤ M by exact_mod_cast h2)
      a.le).trans (le_of_eq ?_)
    unfold pointA
    ring

def Applicable (k M : ℕ) (x : Band) : Prop :=
  (x.large = false ∧ x.l ≤ k ∧ k ≤ x.h ∧ x.a ≤ M) ∨
    (3001 ≤ M ∧ Wide (pointD k M) (pointA k M) x)

theorem region_margin {x : Band} (h : checkBand x = true) :
    (x.total:ℝ)/H + 1/1000 ≤ (x.loss:ℝ)/S := by
  simp only [checkBand,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn : (S:ℝ) ≤ 1000*x.gap := by exact_mod_cast h.1.2
  rw [h.1.1]
  push_cast
  norm_num [S,H] at hn ⊢
  linarith only [hn]

/-- The 58 rows cover all remaining pairs. For each, a specific applicable
entry has the required normalized scalar margin. -/
theorem continuous_regions (k M : ℕ) (hk : 1 ≤ k)
    (hd : 6001 ≤ M ∨ (16 ≤ k ∧ 3001 ≤ M)) :
    ∃ x ∈ regions, Applicable k M x ∧ checkBand x = true ∧
      (x.total:ℝ)/H + 1/1000 ≤ (x.loss:ℝ)/S := by
  obtain ⟨pass,low,_⟩ := band_tests checked_regions
  by_cases hs : k ≤ 720
  · obtain ⟨x,hx,h⟩ := low k hk hs
    simp only [smallBand,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    obtain ⟨⟨⟨mode,l⟩,u⟩,m⟩ := h
    have hM : x.a ≤ M := by split at m <;> omega
    exact ⟨x,hx,Or.inl ⟨mode,l,u,hM⟩,pass _ hx,region_margin (pass _ hx)⟩
  have hm : 3001 ≤ M := by omega
  obtain ⟨x,hx,h⟩ := large_point (show 721 ≤ k by omega) hm
  exact ⟨x,hx,Or.inr ⟨hm,h⟩,pass _ hx,region_margin (pass _ hx)⟩

end
end Prophet58.Ledger
