import Direct.FitTrace
import Direct.FitCode
import Direct.RepeatDense

/-!
# A bound for the whole search, including terminal children

The common set in the counting argument is only a witness. A fixed
search can arrive at the same face in many different orders.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fit
open Repetition Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I] [Fintype I]
    {W : Face I → ℚ} {U : Face I → I → ℚ} {ok : Face I → I → Prop}
    {k b q m D : ℕ} {θ A : ℚ}

def active (ok : Face I → I → Prop) : Finset (Face I) :=
  (Ledger.dictionary ok).filter fun F => ∃ i, ok F i

def activeCap (D k q m : ℕ) : ℕ :=
  2^(2*D) * ((1 + 2*q)^(5*D) * (1 + 2*q*m)^(4*k))

def phaseCap (n D k q m : ℕ) : ℕ := 1 + activeCap D k q m * (n*2)

/-- A probability law that assigns at least the indicated fraction of
the initial weight to every face. -/
structure Dominates (W : Face I → ℚ) (D : ℕ) (w : Input I → ℚ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  norm : ∑ x, w x = 1
  density : ∀ x, w x * (Fintype.card (Input I) : ℚ) ≤ 2 ^ (3*D)
  major : ∀ F, W F ≤ Dense.mass w (Fits F) * W blank

/-- A tag for each face can be chosen along any one arrival. -/
theorem active_bound (h : Moves W U k θ ok) (ht : 0 < θ)
    (hk : 1 ≤ k) (kd : k ≤ D) (qb : k ≤ b*q) (hq : 0 < q)
    (hm : A * 2^b ≤ m * θ) (nn : ∀ G i, 0 ≤ U G i)
    (total : ∀ G, (∑ i, U G i) ≤ A * W G) {w : Input I → ℚ}
    (dom : Dominates W D w) : (active ok).card ≤ activeCap D k q m := by
  by_cases hn : (active ok).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _
  have pop (F : Face I) (hf : F ∈ active ok) :
      1 ≤ Dense.mass w (fun x => Agrees (pins F) x (Unate.pattern F)) * 2^k := by
    obtain ⟨i, use⟩ := (mem_filter.mp hf).2
    simp_rw [← Unate.fits_iff]
    apply le_of_mul_le_mul_right _ (h.positive blank)
    rw [one_mul,mul_right_comm]
    exact (h.popular F i use).trans (mul_le_mul_of_nonneg_right (dom.major F) (by positivity))
  obtain ⟨B,small,share⟩ := Dense.dense_family w (active ok) pins Unate.pattern
    hk kd hn dom.nonneg dom.norm dom.density pop
  let S := (active ok).filter fun F => (pins F \ B).card ≤ 4*k

  have pick (F : Face I) : ∃ ts : I → Fin q, F ∈ S → Tagged W U θ b F ts := by
    by_cases inS : F ∈ S
    · obtain ⟨ts,cert⟩ := tag_reachable h ht qb hq
        (Ledger.mem_dictionary.mp (mem_filter.mp (mem_filter.mp inS).1).1)
      exact ⟨ts, fun _ => cert⟩
    exact ⟨fun _ => ⟨0,hq⟩, fun mem => (inS mem).elim⟩
  choose tag cert using pick
  have count := phase_card_le (m := m) (r := 4*k) S B tag (pool W U θ b)
    (pool_bound ht hm h.positive nn total)
    (fun F hf i hi _ => (cert F hf).found i (mem_filter.mp hi).2)
    (fun _ hf => (mem_filter.mp hf).2)
  exact share.trans (Nat.mul_le_mul_left _ (count.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) small))))

/-- Every non-root insertion has an expanded predecessor. -/
theorem count_dictionary (h : Moves W U k θ ok) (ht : 0 < θ)
    (hk : 1 ≤ k) (kd : k ≤ D) (qb : k ≤ b*q) (hq : 0 < q)
    (hm : A * 2^b ≤ m * θ) (nn : ∀ G i, 0 ≤ U G i)
    (total : ∀ G, (∑ i, U G i) ≤ A * W G) {w : Input I → ℚ}
    (dom : Dominates W D w) :
    (Ledger.dictionary ok).card ≤ phaseCap (Fintype.card I) D k q m := by
  let pairs := active ok ×ˢ (univ : Finset (I × Bool))
  let make : Face I × (I × Bool) → Face I := fun a => pin a.1 a.2.1 a.2.2
  have cover : Ledger.dictionary ok ⊆ insert blank (pairs.image make) := by
    intro F hf
    cases Ledger.mem_dictionary.mp hf with
    | root => exact mem_insert_self _ _
    | @step G i a arr use =>
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨(G,i,a),mem_product.mpr ⟨mem_filter.mpr
        ⟨Ledger.mem_dictionary.mpr arr, i, use⟩,mem_univ _⟩,rfl⟩
  have c := (card_le_card cover).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  rw [show pairs.card = (active ok).card * (Fintype.card I * 2) by
    simp [pairs, Fintype.card_prod]] at c
  rw [phaseCap, Nat.add_comm]
  exact c.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (active_bound h ht hk kd qb hq hm nn total dom)) _)

end Direct.Fit
