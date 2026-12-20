import Direct.AnchorPoint
import Direct.AnchorSum

/-! A field-independent sufficient event for failure of truncation. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

/-- A large monomial can be true even when the truncated value is correct. -/
def liveHigh (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ)
    (w : sample I) : Prop :=
  ∃ U ⊆ full w.1, d ≤ U.card ∧ cf (lifted K t w.2) U ≠ 0

theorem to_hit {p : Pattern I} {w : sample I} {U : Finset I} {d : ℕ}
    (sub : U ⊆ full w.1) (size : d ≤ U.card) (nz : cf (term K p w.2) U ≠ 0) :
    hits p.1 (ones I) p.2 d w ∧ U ⊆ marks p.1 (ones I) w.1 := by
  obtain ⟨reach,agree⟩ := term_location nz
  have ins : U ⊆ marks p.1 (ones I) w.1 := by
    intro i hi
    exact mem_filter.mpr ⟨reach hi,(mem_filter.mp (sub hi)).2⟩
  refine ⟨⟨size.trans (card_le_card ins),?_⟩,ins⟩
  intro i hi
  obtain ⟨e,m⟩ := mem_sdiff.mp hi
  exact agree i (mem_sdiff.mpr ⟨e,mt (@ins i) m⟩)

theorem high_mass (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ) :
    ratMass (liveHigh K t d) ≤ ∑ p ∈ paths t, tailAt p.1.card d := by
  apply path_union t _ d (fun _ => ones I) Prod.snd
  rintro w ⟨U,sub,h,nz⟩
  rw [coeff] at nz
  obtain ⟨p,hp,pnz⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨p,(mem_filter.mp hp).1,(to_hit sub h pnz).1⟩

def isolated (t : UniformBarrier.Tree I) (p : Pattern I) (d : ℕ) (w : sample I) :=
  p ∈ activePaths t ∧ point p.1 (ones I) p.2 d w ∧
    ∀ r ∈ activePaths t, hits r.1 (ones I) r.2 d w → r = p

theorem single_top (K : Type) [Field K] {t : UniformBarrier.Tree I} {p : Pattern I}
    {d : ℕ} {w : sample I} (h : isolated t p d w) :
    cf (lifted K t w.2) (marks p.1 (ones I) w.1) ≠ 0 := by
  let U := marks p.1 (ones I) w.1
  have sub : U ⊆ full w.1 := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  rw [coeff,sum_eq_single_of_mem p h.1]
  · rw [term_top (K := K) (U := marks p.1 (ones I) w.1) p w.2 (filter_subset _ _) h.2.1.2]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  intro r hr ne
  exact Classical.byContradiction fun hn => ne (h.2.2 r hr (to_hit sub h.2.1.1.ge hn).1)

omit [Fintype I] in
theorem one_left {d : ℕ} {X U : Finset I} {f : Map I K}
    (sub : U ⊆ X) (big : d ≤ U.card) (nz : cf f U ≠ 0)
    (single : ∀ V ⊆ X, d ≤ V.card → cf f V ≠ 0 → V = U) :
    low d f X ≠ f X := by
  have diff : f X - low d f X = cf f U := by
    rw [← inversion f X,low,← sum_sub_distrib,sum_eq_single_of_mem U (mem_powerset.mpr sub)]
    · rw [if_neg (not_lt.mpr big),sub_zero]
    intro V hV ne
    split
    · exact sub_self _
    have h : cf f V = 0 := Classical.byContradiction fun hn =>
      ne (single V (mem_powerset.mp hV) (by omega) hn)
    rw [h,sub_zero]
  intro h
  rw [h,sub_self] at diff
  exact nz diff.symm

theorem isolated_wrong (K : Type) [Field K] {t : UniformBarrier.Tree I}
    {p : Pattern I} {d : ℕ} {w : sample I} (h : isolated t p d w) :
    off K t d w := by
  refine one_left ?_ h.2.1.1.ge (single_top K h) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  intro V sub big nz
  rw [coeff] at nz
  obtain ⟨r,hr,n⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨yes,inc⟩ := to_hit sub big n
  obtain rfl := h.2.2 r hr yes
  exact eq_of_subset_of_card_le inc (h.2.1.1.le.trans big)

end Direct.Anchor
