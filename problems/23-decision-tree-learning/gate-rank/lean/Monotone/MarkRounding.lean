import Monotone.PriceScan

/-! The selection proof can use deterministic rounding. The two ends of
each potential loss are distinct, so the objective is affine separately
in each mark. No independence or probability axioms are needed. -/
namespace CubeTree.MarkRounding
open Finset Function
variable {I E : Type} [DecidableEq I]

def affineAt (F : (I → ℚ) → ℚ) (i : I) :=
  ∀ x, F x = (1-x i)*F (update x i 0) + x i*F (update x i 1)

theorem linear (t : ℚ) (i j : I) :
    affineAt (fun x => t*x j) i := by
  intro x
  by_cases e : j = i
  · subst j
    simp [update_self,mul_comm]
  · simp only [update_of_ne e]
    ring

theorem cross (t : ℚ) (i j k : I) (diff : j ≠ k) :
    affineAt (fun x => t*x j*x k) i := by
  intro x
  by_cases e : j = i
  · subst j
    simp only [update_self,update_of_ne diff.symm]
    ring
  by_cases f : k = i
  · subst k
    simp only [update_self,update_of_ne e]
    ring
  simp only [update_of_ne e,update_of_ne f]
  ring

theorem addFamily (s : Finset E) (g : E → (I → ℚ) → ℚ) (i : I)
    (a : ∀ e ∈ s, affineAt (g e) i) :
    affineAt (fun x => ∑ e ∈ s, g e x) i := by
  intro x
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun e he => a e he x)

theorem endpoint (F : (I → ℚ) → ℚ) (i : I) (a : affineAt F i)
    (x : I → ℚ) (lo : 0 ≤ x i) (hi : x i ≤ 1) :
    F x ≤ F (update x i 0) ∨ F x ≤ F (update x i 1) := by
  have eq := a x
  rcases le_total (F (update x i 0)) (F (update x i 1)) with e|e
  · right
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr e)]
  left
  nlinarith [mul_nonneg lo (sub_nonneg.mpr e)]

theorem roundAll (F : (I → ℚ) → ℚ) (a : ∀ i, affineAt F i)
    (P : Finset I) (x : I → ℚ) (ok : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : I → ℚ, F x ≤ F y ∧ (∀ i ∈ P, y i = 0 ∨ y i = 1) ∧
      ∀ i ∉ P, y i = x i := by
  induction P using Finset.induction_on generalizing x with
  | empty => exact ⟨x,le_rfl,by simp,by simp⟩
  | @insert i S hi ih =>
    have e := ok i (mem_insert_self _ _)
    obtain ⟨b,hb,h⟩ : ∃ b : ℚ, (b = 0 ∨ b = 1) ∧ F x ≤ F (update x i b) := by
      rcases endpoint F i (a i) x e.1 e.2 with l|r
      · exact ⟨0,Or.inl rfl,l⟩
      exact ⟨1,Or.inr rfl,r⟩
    have good : ∀ j ∈ S, 0 ≤ update x i b j ∧ update x i b j ≤ 1 := by
      intro j hj
      rw [update_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj))]
      exact ok j (mem_insert_of_mem hj)
    obtain ⟨y,hy,hc,he⟩ := ih (update x i b) good
    refine ⟨y,h.trans hy,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hmem
      · rw [he _ hi,update_self]
        exact hb
      exact hc _ hmem
    intro j hj
    rw [he _ (fun m => hj (mem_insert_of_mem m))]
    exact update_of_ne (fun e => hj (mem_insert.mpr (Or.inl e))) _ _

def obj (P : Finset I) (t : I → ℚ) (edges : Finset E)
    (u v : E → I) (cost : E → ℚ) (x : I → ℚ) :=
  (∑ i ∈ P, t i*x i) - ∑ e ∈ edges, cost e*x (u e)*x (v e)

theorem separate (P : Finset I) (t : I → ℚ) (edges : Finset E)
    (u v : E → I) (cost : E → ℚ) (h : ∀ e ∈ edges, u e ≠ v e) (i : I) :
    affineAt (obj P t edges u v cost) i := by
  intro x
  unfold obj
  have pos := addFamily P (fun j y => t j*y j) i (fun j _ => linear _ _ _) x
  have neg := addFamily edges (fun e y => cost e*y (u e)*y (v e)) i
    (fun e he => cross _ _ _ _ (h e he)) x
  linarith only [pos, neg]

/-- The upper bound on each rounded value may come from different
surviving rows. The initial mark h can be any rational in [0,1]. -/
theorem price (P : Finset I) (t : I → ℚ) (edges : Finset E)
    (u v : E → I) (cost : E → ℚ) (diff : ∀ e ∈ edges, u e ≠ v e)
    (B h : ℚ) (small : 0 ≤ h) (large : h ≤ 1)
    (bound : ∀ y, (∀ i ∈ P, y i = 0 ∨ y i = 1) → obj P t edges u v cost y ≤ B) :
    h*(∑ i ∈ P, t i) ≤ B + h^2*(∑ e ∈ edges, cost e) := by
  obtain ⟨y,hy,mark,_⟩ := roundAll _ (separate P t edges u v cost diff) P
    (fun _ => h) (fun _ _ => ⟨small,large⟩)
  have b := hy.trans (bound y mark)
  unfold obj at b
  rw [← sum_mul,← sum_mul,← sum_mul] at b
  linarith

end CubeTree.MarkRounding
