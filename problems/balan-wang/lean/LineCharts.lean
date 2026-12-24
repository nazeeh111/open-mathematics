import VectorSlope
import LinePacking

/-! Envelopes of the two coordinate charts. -/
noncomputable section
namespace CriticalFrames.Line
open Finset
variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {s : ι → ℝ} {i j : ι}

variable {κ : Type*} {K : Finset κ} {L : ℝ} {f : ι → κ → ℝ}

theorem near_energy (hs : Chart T s) (hl : 0 ≤ L) (hf : Lip T s K L f) :
    (∑ i ∈ T, space T s i * ∑ k ∈ K, (dev T s f i k)^2) ≤ 32 * L :=
  dev_energy hs (fun _ hi => ⟨(space_spec hs hi).1.le,(space_spec hs hi).2.2.1⟩) hl hf

theorem far_energy (hs : Chart T s) (hl : 0 ≤ L) (hf : Lip T s K L f)
    (small : ∀ j ∈ T, |s j| ≤ 1)
    (bound : ∀ j ∈ T, ∑ k ∈ K, (f j k)^2 ≤ 5*L) (hi : i ∉ T) :
    ∃ v : κ → ℝ, (∀ k, 0 ≤ v k) ∧ (∀ j ∈ T, ∀ k, |f j k| ≤ v k) ∧
      (∑ k ∈ K, v k ^ 2) ≤ 1440 * L := by
  let S := insert i T
  let u (j : ι) := if j = i then (2 : ℝ) else s j
  let g (j : ι) (k : κ) := if j = i then (0 : ℝ) else f j k
  let d (j : ι) := if j = i then (1 : ℝ) else 0
  have h₀ : i ∈ S := mem_insert_self _ _
  have un : u i = 2 := if_pos rfl
  have ue (j) (hj : j ∈ T) : u j = s j := if_neg (show j ≠ i from fun e => hi (e ▸ hj))
  have ge (j) (hj : j ∈ T) (k) : g j k = f j k := if_neg (show j ≠ i from fun e => hi (e ▸ hj))
  have g0 (k) : g i k = 0 := if_pos rfl
  have range' (j) (hj : j ∈ T) : 1 ≤ |u j-u i| ∧ |u j-u i| ≤ 3 := by
    rw [ue j hj,un,abs_of_neg (by linarith [(abs_le.mp (small j hj)).2] : s j - 2 < 0)]
    constructor <;> linarith [(abs_le.mp (small j hj)).1,(abs_le.mp (small j hj)).2]
  have ne (j) (hj : j ∈ T) : u j ≠ u i := by
    rw [ue j hj,un]
    linarith [(abs_le.mp (small j hj)).2]
  have hc : Chart S u := by
    constructor
    · intro j hj l hl' e
      rcases mem_insert.mp hj with ej | hj'
      · subst j
        rcases mem_insert.mp hl' with el | hl''
        · exact el.symm
        · exact False.elim (ne _ hl'' e.symm)
      · rcases mem_insert.mp hl' with el | hl''
        · subst l
          exact False.elim (ne _ hj' e)
        · rw [ue j hj',ue l hl''] at e
          exact hs.inj _ hj' _ hl'' e
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [un]; norm_num
      · rw [ue j hj]; exact hs.size j hj
  have hd : Separated S u d := by
    intro j hj
    rcases mem_insert.mp hj with hj | hj
    · subst j
      unfold d
      rw [if_pos rfl]
      refine ⟨by norm_num,?_⟩
      intro l he hne
      exact (range' _ ((mem_insert.mp he).resolve_left (Ne.symm hne))).1
    · have dz : d j = 0 := if_neg (show j ≠ i from fun e => hi (e ▸ hj))
      rw [dz]
      exact ⟨le_refl _,fun _ _ _ => abs_nonneg _⟩
  have step' (j) (hj : j ∈ T) :
      (∑ k ∈ K, (g j k - g i k)^2) ≤ (u j - u i)^2 * (5*L) := by
    simp only [ge j hj,g0,sub_zero]
    have gap : 1 ≤ (u j - u i)^2 := by
      have b := pow_le_pow_left₀ (by norm_num) (range' j hj).1 2
      simpa only [one_pow,sq_abs] using b
    exact (bound j hj).trans (le_mul_of_one_le_left (by linarith) gap)
  have hg : Lip S u K (5*L) g := by
    intro j hj l he
    rcases mem_insert.mp hj with hj | hj <;> rcases mem_insert.mp he with he | he
    · rw [hj,he]
      simp
    · rw [hj]
      exact step' l he
    · rw [he]
      simp_rw [sub_sq_comm (g i _) (g j _),sub_sq_comm (u i) (u j)]
      exact step' j hj
    · simp only [ge j hj,ge l he,ue j hj,ue l he]
      exact (hf _ hj _ he).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have hb := dev_energy hc hd (by linarith) hg
  simp only [d,ite_mul,one_mul,zero_mul,sum_ite_eq',if_pos h₀] at hb
  refine ⟨fun k => 3 * dev S u g i k,fun k =>
    mul_nonneg (by norm_num) (dev_nn u g h₀ k),?_,?_⟩
  · intro j hj k
    have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
    have b := dev_bound hc g h₀ (mem_insert_of_mem hj) hne k
    rw [ge _ hj,g0,sub_zero] at b
    have pr : 0 < |u j - u i| := lt_of_lt_of_le (by norm_num) (range' _ hj).1
    exact ((div_le_iff₀ pr).mp b).trans
      (by dsimp only; rw [mul_comm (3:ℝ)]; exact mul_le_mul_of_nonneg_left (range' j hj).2 (dev_nn _ _ h₀ _))
  · simp only [mul_pow,← mul_sum]
    linarith only [hb]

end CriticalFrames.Line
end
