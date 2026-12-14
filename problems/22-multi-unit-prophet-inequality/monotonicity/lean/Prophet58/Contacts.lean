import Prophet58.Represent

/-!
Complementarity and exclusion of endpoint rates. No regularity of an
assigned label is assumed. Domination by the beta supply suffices.
-/

namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory Filter Topology

variable {k m : ℕ} {A : Maximizer k m}

structure Matched (B : Balanced A) where
  P : Index k (m+1) → Label
  empty : ∀ i, B.F i 1 = 0 → P i = point (q := A.p) ⟨A.pos.le,A.cap⟩
  reads : ∀ i (g : Test), B.F i g = B.F i 1 * (P i).avg g

theorem match_all (B : Balanced A) : Nonempty (Matched B) := by
  choose P hp he using fun i => (B.positive i).as_label (q := A.p) ⟨A.pos.le,A.cap⟩
  exact ⟨⟨P,hp,he⟩⟩

theorem Balanced.mass (B : Balanced A) (i : Index k (m+1)) : 0 ≤ B.F i 1 :=
  B.positive i 1 (fun _ _ => zero_le_one)

theorem Balanced.contact (B : Balanced A) (i : Index k (m+1)) :
    B.F i (cells (matrix A.f) i.1 i.2) = B.F i ⟨A.f,A.cont⟩ := by
  let J : Test := ⟨A.f,A.cont⟩
  let g := fun s : Index k (m+1) => B.F s (cells (matrix A.f) s.1 s.2) - B.F s J
  have hn : ∀ s, 0 ≤ g s := by
    intro s
    exact sub_nonneg.mpr ((B.positive s).mono (fun q hq =>
      supports A.cont k (m+1) _ (Nat.le_of_lt_succ s.1.isLt)
        _ (Nat.le_of_lt_succ s.2.isLt) q hq))
  have hz : ∑ s, g s = 0 := by
    simp only [g,Finset.sum_sub_distrib,B.root,B.constant,A.root,mul_one]
    exact sub_self _
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hn s)).mp
    hz i (Finset.mem_univ i))

variable {B : Balanced A} (R : Matched B) (i : Index k (m+1))

theorem Matched.contact (hw : 0 < B.F i 1) :
    ∀ᵐ q ∂(R.P i).μ, cell (matrix A.f) i.1 i.2 q = A.f q := by
  let f := cells (matrix A.f) i.1 i.2
  let J : Test := ⟨A.f,A.cont⟩
  have h : J ≤ᵐ[(R.P i).μ] f := (R.P i).support.mono (fun q hq =>
    supports A.cont k (m+1) _ (Nat.le_of_lt_succ i.1.isLt)
      _ (Nat.le_of_lt_succ i.2.isLt) q hq)
  have he := B.contact i
  change B.F i f = B.F i J at he
  rw [R.reads i f,R.reads i J] at he
  exact ((integral_eq_iff_of_ae_le ((R.P i).finite J.continuous)
    ((R.P i).finite f.continuous) h).mp (mul_left_cancel₀ hw.ne' he).symm).symm

theorem Matched.interior (hi : 0 < i.2.val) : ∀ᵐ x ∂(R.P i).μ, x ≤ A.p := by
  rcases (B.mass i).eq_or_lt with h|h
  · rw [R.empty i h.symm]
    simp [point]
  filter_upwards [(R.P i).support,R.contact i h] with q hq eq
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hb] at eq
  exact A.positive_cell hq eq

theorem Matched.terminal (hi : i.2.val = 0) : ∀ᵐ x ∂(R.P i).μ, A.p ≤ x := by
  rcases (B.mass i).eq_or_lt with h|h
  · rw [R.empty i h.symm]
    simp [point]
  filter_upwards [(R.P i).support,R.contact i h] with q hq eq
  rw [hi] at eq
  exact A.zero_cell hq eq

theorem Matched.no_atom (hw : 0 < B.F i 1) (g : ℝ → ℝ) (cg : Continuous g)
    (hb : ∀ x ∈ unit, g x ∈ unit) (hu : ∀ x ∈ Ioo (0:ℝ) 1, g x < 1)
    (he : ∀ᵐ x ∂(R.P i).μ, g x = 1) : False := by
  let F := fun n : ℕ => fun x => g x ^ n
  have cf (n : ℕ) : Continuous (F n) := cg.pow _
  have hf : Tendsto (fun n => supply k m (F n)) atTop (𝓝 0) := by
    have t := supply_limit k m (f := fun _ => 0) (B := 1) cf
      (fun n x hx => by
        unfold F
        rw [abs_of_nonneg (pow_nonneg (hb x hx).1 _)]
        exact pow_le_one₀ (hb x hx).1 (hb x hx).2)
      (fun x hx => tendsto_pow_atTop_nhds_zero_of_lt_one
        (hb x (Ioo_subset_Icc_self hx)).1 (hu x hx))
    rwa [supply_const,zero_mul] at t
  have hl : ∀ n, B.F i 1 ≤ supply k m (F n) := by
    intro n
    let G : Test := ⟨F n,cf n⟩
    have h : (R.P i).avg G = 1 := by
      have eq : (G : ℝ → ℝ) =ᵐ[(R.P i).μ] fun _ => (1:ℝ) := by
        filter_upwards [he] with x hx
        change (g x)^n = (1:ℝ)
        rw [hx,one_pow]
      unfold Label.avg
      rw [integral_congr_ae eq,integral_const,measureReal_univ_eq_one,one_smul]
    have u : B.F i G ≤ ∑ j, B.F j G := Finset.single_le_sum
      (fun j _ => B.positive j G (fun x hx => pow_nonneg (hb x hx).1 n))
      (Finset.mem_univ i)
    rw [R.reads i,h,mul_one,B.constant] at u
    exact u
  exact (not_le.mpr hw) (ge_of_tendsto' hf hl)

theorem Matched.live_rate (hw : 0 < B.F i 1) :
    0 < (R.P i).rate ∧ (R.P i).rate < 1 := by
  have h := rate_range (R.P i)
  have hi := (R.P i).finite (g := fun x => x) continuous_id
  have h1 := integrable_const (μ := (R.P i).μ) (1:ℝ)
  have a : (∫ _ : ℝ, (1:ℝ) ∂(R.P i).μ) = 1 := by simp
  constructor
  · apply h.1.lt_of_ne
    intro e
    have hz := (integral_eq_zero_iff_of_nonneg_ae ((R.P i).support.mono (fun x hx => hx.1))
      hi).mp e.symm
    apply R.no_atom i hw (fun x => 1-x) (by fun_prop)
      (fun x hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
      (fun _ hx => sub_lt_self _ hx.1)
    filter_upwards [hz] with x hx
    change x = 0 at hx
    rw [hx,sub_zero]
  · apply h.2.lt_of_ne
    intro e
    have hz := (integral_eq_iff_of_ae_le hi h1 ((R.P i).support.mono
      (fun x hx => hx.2))).mp (e.trans a.symm)
    exact R.no_atom i hw (fun x => x) continuous_id (fun _ hx => hx)
      (fun _ hx => hx.2) hz

end
end Prophet58.Threshold
