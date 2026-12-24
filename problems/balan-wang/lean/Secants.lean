import LineOrder

/-! A maximal estimate for the slopes of a function at irregular sites. -/
noncomputable section
namespace CriticalFrames.Line
open Finset
variable {ι : Type*} {T : Finset ι} {s : ι → ℝ} {i j : ι}


def secant (s f : ι → ℝ) (i j : ι) : ℝ :=
  if s i < s j then |f j - f i| / (s j - s i) else 0

def forward (T : Finset ι) (s f : ι → ℝ) (i : ι) : ℝ :=
  if h : T.Nonempty then T.sup' h (secant s f i) else 0

theorem forward_witness (s f : ι → ℝ) (hi : i ∈ T) :
    ∃ j ∈ T, forward T s f i = secant s f i j ∧
    ∀ k ∈ T, secant s f i k ≤ forward T s f i := by
  have hn : T.Nonempty := ⟨i,hi⟩
  rw [forward,dif_pos hn]
  obtain ⟨j,hj,e⟩ := T.exists_mem_eq_sup' hn (secant s f i)
  exact ⟨j,hj,e,fun k hk => Finset.le_sup' (secant s f i) hk⟩

theorem forward_nonneg (s f : ι → ℝ) (hi : i ∈ T) : 0 ≤ forward T s f i := by
  obtain ⟨_,_,_,ha⟩ := forward_witness s f hi
  simpa [secant] using ha _ hi

theorem forward_pos {f : ι → ℝ} (hi : i ∈ T) (hp : 0 < forward T s f i) :
    ∃ j ∈ T, s i < s j ∧ forward T s f i * (s j - s i) = |f j - f i| := by
  obtain ⟨j,hj,e,_⟩ := forward_witness s f hi
  by_cases hh : s i < s j
  · rw [secant,if_pos hh] at e
    exact ⟨j,hj,hh,(eq_div_iff (sub_pos.mpr hh).ne').mp e⟩
  · rw [secant,if_neg hh] at e
    exact False.elim (hp.ne' e)

theorem forward_weak (hs : Chart T s) (f : ι → ℝ) (t : ℝ) (ht : 0 < t) :
    0 ≤ ∑ i ∈ T, if t ≤ forward T s f i then
      |f (step T s i) - f i| - t * gap T s i else 0 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp
  let X (i j : ι) := if s i < s j then |f j - f i| - t * (s j - s i) else 0
  obtain ⟨l,hl,h₁⟩ := T.exists_min_image s hn
  obtain ⟨r,hr,h₂⟩ := T.exists_max_image s hn
  choose j hj hmax using fun i => T.exists_max_image (X i) hn
  let F := fun i => X i (j i)
  have hF (i) (hi : i ∈ T) : 0 ≤ F i := by
    simpa only [F,X,lt_self_iff_false,if_false] using hmax i i hi
  have hr' : F r = 0 := if_neg (not_lt.mpr (h₂ _ (hj r)))
  have base : 0 ≤ ∑ i ∈ T, (F i - F (step T s i)) := by
    have he := telescope hs hl hr h₁ h₂ F
    rw [hr',sum_sub_distrib] at he
    rw [sum_sub_distrib]
    linarith only [he,hF l hl]
  refine base.trans (sum_le_sum ?_)
  intro i hi
  let u := step T s i
  have bound (k) (hk : k ∈ T) (he : s i < s k) :
      X i k - F u ≤ |f u - f i| - t * gap T s i := by
    have he' := (step_spec hk he).2.2
    have aux : |f k - f u| - t * (s k - s u) ≤ F u := by
      rcases he'.eq_or_lt with e | e
      · have eq : u = k := hs.inj _ (step_mem s hi) _ hk e
        rw [eq,sub_self,abs_zero,sub_self,mul_zero,sub_zero]
        exact hF k hk
      · change s u < s k at e
        simpa only [F,X,if_pos e] using hmax u k hk
    have tri := abs_sub_le (f k) (f u) (f i)
    unfold X
    rw [if_pos he]
    change _ ≤ _ - t * (s u - s i)
    linarith only [aux,tri]
  split
  next ho =>
    by_cases hj' : s i < s (j i)
    · exact bound _ (hj i) hj'
    · have z : F i = 0 := if_neg hj'
      obtain ⟨k,hk,he,hm⟩ := forward_pos hi (ht.trans_le ho)
      have b : 0 ≤ X i k := by
        unfold X
        rw [if_pos he,← hm]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ho (sub_nonneg.mpr he.le))
      change F i - F u ≤ _
      rw [z]
      exact (sub_le_sub b (le_refl (F u))).trans (bound _ hk he)
  next ho =>
    have hf : F i ≤ 0 := by
      by_cases hj' : s i < s (j i)
      · obtain ⟨_,_,_,ha⟩ := forward_witness s f hi
        have ha' := ha _ (hj i)
        rw [secant,if_pos hj'] at ha'
        have hlt := (div_lt_iff₀ (sub_pos.mpr hj')).mp (ha'.trans_lt (not_le.mp ho))
        exact by unfold F X; rw [if_pos hj']; exact sub_nonpos.mpr hlt.le
      · exact le_of_eq (if_neg hj')
    exact sub_nonpos.mpr (hf.trans (hF _ (step_mem s hi)))

def Separated (T : Finset ι) (s d : ι → ℝ) : Prop :=
  ∀ i ∈ T, 0 ≤ d i ∧ ∀ j ∈ T, i ≠ j → d i ≤ |s j-s i|

theorem Separated.neg {d : ι → ℝ} (h : Separated T s d) :
    Separated T (fun i => -s i) d := by
  intro i hi
  refine ⟨(h _ hi).1,?_⟩
  intro j hj hn
  dsimp
  rw [neg_sub_neg,abs_sub_comm]
  exact (h _ hi).2 _ hj hn

theorem forward_energy (hs : Chart T s) (f : ι → ℝ) {d : ι → ℝ} (hd : Separated T s d) :
    (∑ i ∈ T, d i * (forward T s f i)^2) ≤
      4 * ∑ i ∈ T, (f (step T s i)-f i)^2 / gap T s i := by
  let M := forward T s f
  let g := gap T s
  let b (i) := |f (step T s i)-f i|
  have hl := CriticalFrames.layers T g M b (fun i _ => gap_nonneg _ _ _)
    (fun i hi => forward_nonneg _ _ hi) (forward_weak hs f)
  have e (i) (hi : i ∈ T) :
      d i * (M i)^2 + 2 * (2*M i*b i - (M i)^2*g i) ≤
        4 * ((f (step T s i)-f i)^2 / g i) := by
    have hp : 0 ≤ g i := gap_nonneg T s i
    have hb : (f (step T s i)-f i)^2 / g i ≥ 0 := div_nonneg (sq_nonneg _) hp
    rcases (show 0 ≤ M i from forward_nonneg _ _ hi).eq_or_lt with eq | ho
    · rw [← eq]
      linarith only [hb]
    obtain ⟨j,hj,hij,_⟩ := forward_pos hi ho
    obtain ⟨hh,he,_⟩ := step_spec hj hij
    have hg : 0 < g i := sub_pos.mpr he
    have hne : i ≠ step T s i := fun h => he.ne (congrArg s h)
    have he' := (hd i hi).2 _ hh hne
    rw [abs_of_pos (sub_pos.mpr he)] at he'
    have hb' := mul_le_mul_of_nonneg_right he' (sq_nonneg (M i))
    have ha : (M i)^2 * g i + 2 * (2*M i*b i - (M i)^2*g i) ≤ 4 * (b i ^ 2 / g i) := by
      apply le_of_mul_le_mul_right _ hg
      rw [mul_assoc (4 : ℝ),div_mul_cancel₀ _ hg.ne']
      linarith only [sq_nonneg (M i * g i - 2*b i)]
    have hb'' : b i ^ 2 = (f (step T s i)-f i)^2 := sq_abs _
    rw [hb''] at ha
    change d i ≤ g i at he'
    have hlow : d i * M i ^ 2 ≤ M i ^ 2 * g i := by
      rw [mul_comm (M i ^ 2)]; exact hb'
    exact (add_le_add hlow (le_refl _)).trans ha
  have hsum := sum_le_sum e
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) hl)).trans hsum

end CriticalFrames.Line
end
