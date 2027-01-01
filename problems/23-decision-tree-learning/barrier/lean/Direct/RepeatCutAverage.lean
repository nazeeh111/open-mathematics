import Direct.RepeatCutBound
import Direct.RepeatFilterUniform

/-!
# The uniform average on a pinned face

Only free coordinates are queried. Flipping such a coordinate pairs
words of the face, so averaging over the actual face gives the recursive
batch score even when different paths have different lengths.
-/

open Finset UniformBarrier Direct.Repetition.Filter
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

variable {I R K : Type} [DecidableEq I] [Fintype I] {F : Face I} {i : I}
  {G : Rows I R} {S : Finset R} {t : DT I} {q r L : ℕ}

def cube (F : Face I) : Finset (Input I) := univ.filter (Fits F)

theorem cube_nonempty (F : Face I) : (cube F).Nonempty := by
  refine ⟨fun i => (F i).getD false,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro j b e
  simp [e]

theorem flip_mem (free : F i = none) (x : Input I) :
    x ∈ cube F ↔ Filter.flip i x ∈ cube F := by
  simp only [cube,mem_filter,mem_univ,true_and]
  constructor
  · intro fit j b e
    have ne : j ≠ i := by rintro rfl; simp [free] at e
    simpa [Filter.flip,ne] using fit j b e
  · intro fit j b e
    have ne : j ≠ i := by rintro rfl; simp [free] at e
    simpa [Filter.flip,ne] using fit j b e

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem average_score (G : Rows I R) (w : R → K) (S : Finset R)
    (u : Batch I) (fr : u.Fresh) (free : ∀ j ∈ u.queries, F j = none) :
    (∑ x ∈ cube F, ∑ p ∈ run G x S u, w p) / (cube F).card = score G w S u := by
  have pos : 0 < ((cube F).card : K) := Nat.cast_pos.mpr (card_pos.mpr (cube_nonempty F))
  apply (div_eq_iff pos.ne').mpr
  induction u generalizing S with
  | stop => simp [run,score,nsmul_eq_mul,mul_comm]
  | ask i l h il ih =>
    rw [Batch.Fresh] at fr
    rw [Batch.queries] at free
    obtain ⟨hl,hh,fl,fh⟩ := fr
    have a := il (keep G S i false) fl (fun j m => free j (mem_insert_of_mem (mem_union_left _ m)))
    have b := ih (keep G S i true) fh (fun j m => free j (mem_insert_of_mem (mem_union_right _ m)))
    have pair := sum_congr (s₁ := cube F) rfl fun x _ => flip_pair G w S i l h hl hh x
    have e : (∑ x ∈ cube F, ∑ p ∈ run G (Filter.flip i x) S (.ask i l h), w p) =
        ∑ x ∈ cube F, ∑ p ∈ run G x S (.ask i l h), w p :=
      sum_equiv (Filter.flip i) (flip_mem (free i (mem_insert_self _ _))) (fun _ _ => rfl)
    rw [sum_add_distrib,sum_add_distrib,e,a,b] at pair
    rw [score]
    linarith only [pair]

def mean (G : Rows I R) (S : Finset R) (F : Face I) (u : Batch I) : K :=
  (∑ x ∈ cube F, ((run G x S u).card : K)) / (cube F).card

theorem mean_eq (G : Rows I R) (S : Finset R) (u : Batch I)
    (fr : u.Fresh) (free : ∀ j ∈ u.queries, F j = none) :
    mean G S F u = score G (fun _ => (1 : K)) S u := by
  simpa [mean,nsmul_eq_mul] using average_score G (fun _ => (1 : K)) S u fr free

theorem mean_ways (a : Compatible G S F) (ok : Correct G S t F)
    (cap : ∀ p ∈ S, ways t (G p true) (G p false) ≤ q) (d : ℕ) :
    mean G S F (hidden t F d) ≤ (S.card : K) * q / 2^d := by
  obtain ⟨fr,_,free⟩ := hidden_shape t F d
  rw [mean_eq G S _ fr free]
  exact score_ways a ok cap d

theorem mean_read (a : Compatible G S F) (ok : Correct G S t F)
    (cap : ∀ j, occurs j t ≤ r)
    (short : ∀ p ∈ S, (G p true).card ≤ L) (d : ℕ) :
    mean G S F (hidden t F d) ≤ (S.card : K) * r * L / 2^d := by
  obtain ⟨fr,_,free⟩ := hidden_shape t F d
  rw [mean_eq G S _ fr free]
  exact score_read a ok cap (fun p m => (card_le_card inter_subset_left).trans (short p m)) d

end Direct.Repetition.Cut
