import PlanePairs
import LineCharts

/-! The short chart and bounds on lifted row coordinates. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}


def windowSet (a : ArrayR n m) (H : Sites n) (u v : Vec m) (c : ℝ) : Sites n :=
  Hᶜ.filter (fun i => |ip (a i) v| ≤ c * |ip (a i) u|)

theorem window_ok {c : ℝ} (hi : i ∈ windowSet a H u v c) :
    i ∉ H ∧ |ip (a i) v| ≤ c * |ip (a i) u| :=
  ⟨mem_compl.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem window_sub (a : ArrayR n m) (H : Sites n) (u v : Vec m)
    {c d : ℝ} (h : c ≤ d) : windowSet a H u v c ⊆ windowSet a H u v d := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(window_ok hi).2.trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

theorem Stable.orientation (h : Stable a t) (hc : H.card + 2 = m) :
    ∃ u v, Plane a H u v ∧ Hᶜ.card ≤ 2 * (windowSet a H u v 1).card := by
  obtain ⟨u,v,b⟩ := h.plane hc
  let X := windowSet a H u v 1
  let Y := windowSet a H v u 1
  have he : Hᶜ ⊆ X ∪ Y := by
    intro i hi
    rcases le_total |ip (a i) v| |ip (a i) u| with e | e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,by simpa using e⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,by simpa using e⟩))
  have ht := (card_le_card he).trans (card_union_le X Y)
  by_cases hu : Hᶜ.card ≤ 2*X.card
  · exact ⟨u,v,b,hu⟩
  · exact ⟨v,u,b.swap,show Hᶜ.card ≤ 2*Y.card by omega⟩

theorem Stable.window_nonzero (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) {c : ℝ} (hi : i ∈ windowSet a H u v c) :
    ip (a i) u ≠ 0 := by
  obtain ⟨hj,e⟩ := window_ok hi
  intro hz
  rw [hz,abs_zero,mul_zero] at e
  have he := abs_nonpos_iff.mp e
  have hp := h.proj_pos (show H.card < m by omega) hj
  rw [b.decomp,hz,he,zero_smul,zero_smul,add_zero,sq_zero] at hp
  exact lt_irrefl _ hp

theorem Stable.window_bound (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) {c : ℝ} (hi : i ∈ windowSet a H u v c) :
    |slope a u v i| ≤ c := by
  rw [slope,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (h.window_nonzero hc b hi))).mpr (window_ok hi).2

theorem Plane.sq_pr (b : Plane a H u v) (x : Vec m) :
    sq (pr a H x) = ip x u ^ 2 + ip x v ^ 2 := by
  rw [← pr_self,b.decomp,ip_add,ip_smul,ip_smul,pow_two,pow_two]

theorem Plane.sq_split (b : Plane a H u v) (e : ip (a i) u ≠ 0) :
    sq (pr a H (a i)) = ip (a i) u ^ 2 * (1 + (slope a u v i)^2) := by
  rw [b.sq_pr,mul_add,mul_one,← mul_pow,slope,mul_div_cancel₀ _ e]

theorem Stable.height_size (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) {c : ℝ} (h2 : c ≤ 2) (hi : i ∈ windowSet a H u v c) :
    (∑ k ∈ H, height a H u i k ^ 2) ≤ 5*t⁻¹ := by
  have hn := (window_ok hi).1
  have he := h.window_nonzero hc b hi
  obtain ⟨B,hB,hb⟩ := h.extend
    (show (insert i H).card ≤ m by rw [card_insert_of_not_mem hn]; omega)
  have hH : H ⊆ B := fun _ e => hB (mem_insert_of_mem e)
  have h_i : i ∈ B := hB (mem_insert_self _ _)
  have e (k) (hk : k ∈ H) : ip (dual a B k) (pr a H (a i)) =
      ip (a i) u * height a H u i k := by
    have hki : k ≠ i := fun e => hn (e ▸ hk)
    have nh : Null a H (dual a B k - dual a H k) := by
      intro j hj
      rw [ip_sub,h.dual_ip hb.le (hH hj) (hH hk),h.dual_ip (by omega) hj hk,sub_self]
    have ee := pr_ip (a i) nh
    rw [ip_sub,ip_sub,h.dual_ip hb.le h_i (hH hk),if_neg hki,
      ip_comm (pr a H (a i)) (dual a H k),
      dual_null a k (pr_null _ _ _) hk,sub_zero,zero_sub] at ee
    rw [ip_comm,height,mul_div_cancel₀ _ he,ee]
  have eq := h.restrict_coeff hb H hH (pr a H (a i))
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero he)
  rw [mul_sum]
  have hu : 1 + slope a u v i ^ 2 ≤ 5 := by
    have hh := (h.window_bound hc b hi).trans h2
    have hz := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hz
    linarith only [hz]
  calc
    _ = ∑ k ∈ H, ip (dual a B k) (pr a H (a i)) ^ 2 := by
      apply sum_congr rfl
      intro k hk
      rw [e k hk,mul_pow]
    _ ≤ _ := eq.trans (by
      rw [b.sq_split he]
      have v := mul_le_mul_of_nonneg_left hu
        (mul_nonneg (inv_nonneg.mpr h.pos.le) (sq_nonneg (ip (a i) u)))
      linarith only [v])

theorem Stable.chart (h : Stable a t) (hc : H.card + 2 = m)
    (b : Plane a H u v) {c : ℝ} (h2 : c ≤ 2) :
    Line.Chart (windowSet a H u v c) (slope a u v) ∧
    Line.Lip (windowSet a H u v c) (slope a u v) H t⁻¹ (height a H u) := by
  constructor
  · refine ⟨?_,fun i hi => (h.window_bound hc b hi).trans h2⟩
    intro i hi j hj eq
    by_contra hn
    exact (h.difference hc ⟨(window_ok hi).1,(window_ok hj).1,hn⟩ b
      (h.window_nonzero hc b hi) (h.window_nonzero hc b hj)).1 eq
  · intro i hi j hj
    by_cases hn : i = j
    · subst j; simp
    have p : Pair H i j := ⟨(window_ok hi).1,(window_ok hj).1,hn⟩
    have eq := (h.difference hc p b (h.window_nonzero hc b hi) (h.window_nonzero hc b hj)).2
    have l := h.restrict_coeff (p.card.trans hc) H
      (fun _ h' => mem_insert_of_mem (mem_insert_of_mem h')) v
    rw [b.unitR,mul_one] at l
    calc
      _ = (slope a u v j - slope a u v i)^2 *
          ∑ k ∈ H, ip (dual a (block H i j) k) v ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [eq _ hk,mul_pow,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left l (sq_nonneg _)

end CriticalFrames.Geometry
end
