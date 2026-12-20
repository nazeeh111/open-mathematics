import Direct.AnchorTerm
import Direct.AnchorTail

/-! Shifted expansions of arbitrary ordinary trees and the truncation event. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

def activePaths (t : UniformBarrier.Tree I) :=
  (paths t).filter fun p => t.run p.2

theorem expr (t : UniformBarrier.Tree I) (a : Input I) (D : Finset I) :
    lifted K t a D = ∑ p ∈ activePaths t, term K p a D := by
  let z := flip a D
  have hp : view t z ∈ paths t := mem_image_of_mem _ (mem_univ z)
  have h := (path_iff hp z).mpr rfl
  have same := value_at hp z h
  have eq : ∀ p ∈ activePaths t, p ≠ view t z → term K p a D = 0 := by
    intro p hq diff
    have no : ¬ Agrees p.1 z p.2 := fun e =>
      diff ((path_iff (mem_filter.mp hq).1 z).mp e).symm
    exact if_neg no
  change (if t.run z then (1:K) else 0) = _
  cases e : t.run z
  · rw [sum_eq_zero]
    · rfl
    intro p hq
    apply eq p hq
    rintro rfl
    have m := (mem_filter.mp hq).2
    rw [← same,e] at m
    contradiction
  have hv : view t z ∈ activePaths t :=
    mem_filter.mpr ⟨hp,same.symm.trans e⟩
  rw [sum_eq_single_of_mem _ hv eq]
  change (1 : K) = term K (view t z) a D
  exact (if_pos h).symm

theorem coeff (t : UniformBarrier.Tree I) (a : Input I) (U : Finset I) :
    cf (lifted K t a) U = ∑ p ∈ activePaths t, cf (term K p a) U := by
  simp only [cf,expr,mul_sum]
  rw [sum_comm]

def low (d : ℕ) (f : Map I K) (X : Finset I) : K :=
  ∑ U ∈ X.powerset, if U.card < d then cf f U else 0

def full (y : Input I) : Finset I := univ.filter fun i => y i

def off (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ)
    (w : sample I) : Prop :=
  low d (lifted K t w.2) (full w.1) ≠ lifted K t w.2 (full w.1)

omit [Fintype I] in
theorem missed {X : Finset I} {d : ℕ} {f : Map I K} (ne : low d f X ≠ f X) :
    ∃ U ⊆ X, d ≤ U.card ∧ cf f U ≠ 0 := by
  by_contra! h
  apply ne
  rw [← inversion f X]
  exact sum_congr rfl fun U hU => by
    split
    · rfl
    exact (h U (mem_powerset.mp hU) (by omega)).symm

theorem off_path (t : UniformBarrier.Tree I) (d : ℕ) (w : sample I)
    (h : off K t d w) :
    ∃ p ∈ paths t, hits p.1 (ones I) p.2 d w := by
  obtain ⟨U,sub,degree,nz⟩ := missed h
  rw [coeff] at nz
  obtain ⟨p,hp,n⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨reach,agree⟩ := term_location n
  have ins : U ⊆ marks p.1 (ones I) w.1 := by
    intro i hi
    exact mem_filter.mpr ⟨reach hi,(mem_filter.mp (sub hi)).2⟩
  refine ⟨p,(mem_filter.mp hp).1,degree.trans (card_le_card ins),?_⟩
  intro i hi
  obtain ⟨e,m⟩ := mem_sdiff.mp hi
  exact agree i (mem_sdiff.mpr ⟨e,mt (@ins i) m⟩)

theorem truncate (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ) :
    ratMass (off K t d) ≤ ∑ p ∈ paths t, tailAt p.1.card d :=
  path_union t _ d (fun _ => ones I) Prod.snd (off_path t d)

theorem truncate_exp (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ) :
    ratMass (off K t d) ≤ (t.leaves : ℚ)*(2/3 : ℚ)^d :=
  (truncate K t d).trans (paths_exp _ _)

end Direct.Anchor
