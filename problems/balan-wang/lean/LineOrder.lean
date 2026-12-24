import Maximal

/-! Finite ordered charts. All order comparisons are on distinct real labels. -/
noncomputable section
namespace CriticalFrames.Line
open Finset
variable {ι : Type*} {T : Finset ι} {s : ι → ℝ} {i j : ι}


structure Chart (T : Finset ι) (s : ι → ℝ) : Prop where
  inj : ∀ i ∈ T, ∀ j ∈ T, s i = s j → i = j
  size : ∀ i ∈ T, |s i| ≤ 2

theorem Chart.neg (hs : Chart T s) : Chart T (fun i => -s i) := by
  refine ⟨fun i hi j hj e => hs.inj i hi j hj (neg_inj.mp e),?_⟩
  intro i hi
  simpa using hs.size i hi

def ahead (T : Finset ι) (s : ι → ℝ) (i : ι) := T.filter (fun j => s i < s j)

def step (T : Finset ι) (s : ι → ℝ) (i : ι) : ι :=
  if h : (ahead T s i).Nonempty then
    ((ahead T s i).exists_min_image s h).choose
  else i

def gap (T : Finset ι) (s : ι → ℝ) (i : ι) := s (step T s i) - s i

theorem step_spec (hj : j ∈ T) (h : s i < s j) :
    step T s i ∈ T ∧ s i < s (step T s i) ∧ s (step T s i) ≤ s j := by
  have hi : j ∈ ahead T s i := mem_filter.mpr ⟨hj,h⟩
  have he : (ahead T s i).Nonempty := ⟨j,hi⟩
  rw [step,dif_pos he]
  obtain ⟨h0,h1⟩ := ((ahead T s i).exists_min_image s he).choose_spec
  exact ⟨(mem_filter.mp h0).1,(mem_filter.mp h0).2,h1 _ hi⟩

theorem step_mem (s : ι → ℝ) (hi : i ∈ T) : step T s i ∈ T := by
  by_cases h : (ahead T s i).Nonempty
  · obtain ⟨j,hj⟩ := h
    exact (step_spec (mem_filter.mp hj).1 (mem_filter.mp hj).2).1
  · rwa [step,dif_neg h]

theorem step_last (h : ∀ j ∈ T, s j ≤ s i) : step T s i = i := by
  have he : ¬(ahead T s i).Nonempty := by
    rintro ⟨j,hj⟩
    exact (not_lt.mpr (h j (mem_filter.mp hj).1)) (mem_filter.mp hj).2
  rw [step,dif_neg he]

theorem gap_nonneg (T : Finset ι) (s : ι → ℝ) (i : ι) : 0 ≤ gap T s i := by
  unfold gap
  by_cases h : (ahead T s i).Nonempty
  · obtain ⟨j,hj⟩ := h
    exact sub_nonneg.mpr (step_spec (mem_filter.mp hj).1 (mem_filter.mp hj).2).2.1.le
  · rw [step,dif_neg h,sub_self]

theorem step_inj (hs : Chart T s) {r : ι} (hr : r ∈ T)
    (hi : i ∈ T) (hj : j ∈ T) (hi' : s i < s r) (hj' : s j < s r)
    (eq : step T s i = step T s j) : i = j := by
  rcases lt_trichotomy (s i) (s j) with h | h | h
  · have e := (step_spec hj h).2.2
    rw [eq] at e
    exact False.elim (not_lt.mpr e (step_spec hr hj').2.1)
  · exact hs.inj _ hi _ hj h
  · have e := (step_spec hi h).2.2
    rw [← eq] at e
    exact False.elim (not_lt.mpr e (step_spec hr hi').2.1)

theorem least_cut (hs : Chart T s) {l : ι} (hl : l ∈ T)
    (he : ∀ j ∈ T, s l ≤ s j) (hi : i ∈ T) (hne : i ≠ l) : s l < s i :=
  lt_of_le_of_ne (he _ hi) (fun e => hne (hs.inj _ hi _ hl e.symm))

theorem last_cut (hs : Chart T s) {r : ι} (hr : r ∈ T)
    (he : ∀ j ∈ T, s j ≤ s r) (hi : i ∈ T) (hne : i ≠ r) : s i < s r :=
  lt_of_le_of_ne (he _ hi) (fun e => hne (hs.inj _ hi _ hr e))

theorem telescope (hs : Chart T s) {l r : ι} (hl : l ∈ T) (hr : r ∈ T)
    (h₁ : ∀ j ∈ T, s l ≤ s j) (h₂ : ∀ j ∈ T, s j ≤ s r) (f : ι → ℝ) :
    (∑ i ∈ T, (f (step T s i) - f i)) = f r - f l := by
  classical
  have h (i) (hi : i ∈ T.erase r) : s i < s r :=
    last_cut hs hr h₂ (mem_of_mem_erase hi) (mem_erase.mp hi).1
  have e : (∑ i ∈ T.erase r, f (step T s i)) = ∑ i ∈ T.erase l, f i := by
    refine sum_bij (fun i _ => step T s i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      obtain ⟨hm,hi',_⟩ := step_spec hr (h _ hi)
      refine mem_erase.mpr ⟨?_,hm⟩
      intro eq
      change step T s i = l at eq
      rw [eq] at hi'
      exact not_lt.mpr (h₁ i (mem_of_mem_erase hi)) hi'
    · intro i hi j hj
      exact step_inj hs hr (mem_of_mem_erase hi) (mem_of_mem_erase hj) (h _ hi) (h _ hj)
    · intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      let Z := T.filter (fun i => s i < s j)
      have hz : Z.Nonempty := ⟨l,mem_filter.mpr ⟨hl,least_cut hs hl h₁ hj' hne⟩⟩
      obtain ⟨i,hi,hmax⟩ := Z.exists_max_image s hz
      obtain ⟨hi',hij⟩ := mem_filter.mp hi
      obtain ⟨hm,hlt,hle⟩ := step_spec hj' hij
      refine ⟨i,mem_erase.mpr ⟨?_,hi'⟩,hs.inj _ hm _ hj' ?_⟩
      · intro eq
        rw [eq] at hij
        exact not_lt.mpr (h₂ _ hj') hij
      · exact hle.eq_or_lt.resolve_right (fun h' =>
          not_lt.mpr (hmax _ (mem_filter.mpr ⟨hm,h'⟩)) hlt)
  rw [sum_sub_distrib,← sum_erase_add _ (fun i => f (step T s i)) hr,
    step_last h₂,e,← sum_erase_add _ f hl]
  ring

theorem gap_sum (hs : Chart T s) : ∑ i ∈ T, gap T s i ≤ 4 := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · norm_num
  obtain ⟨l,hl,h₁⟩ := T.exists_min_image s hn
  obtain ⟨r,hr,h₂⟩ := T.exists_max_image s hn
  unfold gap
  rw [telescope hs hl hr h₁ h₂ s]
  linarith [(abs_le.mp (hs.size l hl)).1,(abs_le.mp (hs.size r hr)).2]

end CriticalFrames.Line
end
