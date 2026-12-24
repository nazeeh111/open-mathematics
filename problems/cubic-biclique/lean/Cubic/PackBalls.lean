import Cubic.PackingDefs

/-! Closed balls in graphs of maximum degree three. Count each layer
using only edges that leave the preceding ball. -/

namespace Cubic.Stability.Packing
open Finset Edges
variable {V : Type*} [Fintype V] [DecidableEq V] {E F : Edges V} {w v u : V} {r : ℕ}

noncomputable def ball (E : Edges V) (w : V) : ℕ → Finset V :=
  Nat.rec (motive := fun _ => Finset V) {w} (fun _ B => B ∪ B.biUnion E.nbr)

theorem mem_ball_succ : v ∈ ball E w (r+1) ↔
    v ∈ ball E w r ∨ ∃ u ∈ ball E w r, E.Adj u v := by
  change v ∈ ball E w r ∪ (ball E w r).biUnion E.nbr ↔ _
  simp only [mem_union, mem_biUnion, mem_nbr]

theorem ball_next : ball E w r ⊆ ball E w (r+1) :=
  fun _ h => mem_ball_succ.mpr (.inl h)

theorem ball_self (E : Edges V) (w : V) (r : ℕ) : w ∈ ball E w r := by
  induction r with
  | zero => exact mem_singleton_self _
  | succ r ih => exact ball_next ih

theorem ball_step (hu : u ∈ ball E w r) (hv : E.Adj u v) : v ∈ ball E w (r+1) :=
  mem_ball_succ.mpr (.inr ⟨u,hu,hv⟩)

private theorem ball_push (hw : E.Adj w u) (hv : v ∈ ball E u r) : v ∈ ball E w (r+1) := by
  induction r generalizing v with
  | zero =>
    obtain rfl : v = u := mem_singleton.mp hv
    exact ball_step (ball_self E w 0) hw
  | succ r ih =>
    rcases mem_ball_succ.mp hv with h | ⟨z,hz,h⟩
    · exact ball_next (ih h)
    · exact ball_step (ih hz) h

theorem ball_symm (hv : v ∈ ball E w r) : w ∈ ball E v r := by
  induction r generalizing v with
  | zero => exact mem_singleton.mpr (mem_singleton.mp hv).symm
  | succ r ih =>
    rcases mem_ball_succ.mp hv with h | ⟨z,hz,h⟩
    · exact ball_next (ih h)
    · exact ball_push h.symm (ih hz)

theorem ball_mono (h : F ⊆ E) (w : V) (r : ℕ) : ball F w r ⊆ ball E w r := by
  induction r with
  | zero => exact Subset.rfl
  | succ r ih =>
    intro v hv
    rcases mem_ball_succ.mp hv with h' | ⟨z,hz,h'⟩
    · exact ball_next (ih h')
    · exact ball_step (ih hz) (h'.mono h)

theorem far_of_miss (hw : w ∉ ball E u (r+1)) (hv : v ∈ ball E w r) :
    v ≠ u ∧ ¬ E.Adj u v := by
  constructor
  · rintro rfl
    exact hw (ball_next (ball_symm hv))
  · exact fun h => hw (ball_symm (ball_step hv h.symm))

omit [Fintype V] in
theorem union_bound {ι : Type*} {s : Finset ι} {f : ι → Finset V} {k : ℕ}
    (h : ∀ i ∈ s, (f i).card ≤ k) : (s.biUnion f).card ≤ k * s.card := by
  calc
    _ ≤ ∑ i ∈ s, (f i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ s, k := sum_le_sum h
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private noncomputable def layer (E : Edges V) (w : V) (r : ℕ) : Finset V :=
  ball E w (r+1) \ ball E w r

private theorem previous (hv : v ∈ layer E w r) : ∃ u ∈ ball E w r, E.Adj u v :=
  (mem_ball_succ.mp (mem_sdiff.mp hv).1).resolve_left (mem_sdiff.mp hv).2

/-- Each vertex in a new layer has at most two neighbours still farther out. -/
private theorem forward (he : E.Simple) (hd : ∀ i, E.deg i ≤ 3)
    (hv : v ∈ layer E w r) : (E.nbr v \ ball E w r).card ≤ 2 := by
  obtain ⟨u,hu,huv⟩ := previous hv
  have sub : E.nbr v \ ball E w r ⊆ E.wing v u := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    exact mem_wing.mpr ⟨fun eq => hn (eq.symm ▸ hu),mem_nbr.mp ha⟩
  apply (card_le_card sub).trans
  rw [card_wing he huv.symm]
  have := hd v
  omega

private theorem layer_bound (he : E.Simple) (hd : ∀ i, E.deg i ≤ 3) (w : V) (r : ℕ) :
    (layer E w r).card ≤ 3 * 2 ^ r := by
  induction r with
  | zero =>
    have sub : layer E w 0 ⊆ E.nbr w := by
      intro v hv
      obtain ⟨u,hu,h⟩ := previous hv
      obtain rfl : u = w := mem_singleton.mp hu
      exact mem_nbr.mpr h
    rw [pow_zero,mul_one]
    exact (card_le_card sub).trans ((card_nbr he w).trans_le (hd w))
  | succ r ih =>
    let f := fun v => E.nbr v \ ball E w r
    have sub : layer E w (r+1) ⊆ (layer E w r).biUnion f := by
      intro z hz
      obtain ⟨v,hv,h⟩ := previous hz
      have hn := (mem_sdiff.mp hz).2
      refine mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,mem_sdiff.mpr ⟨mem_nbr.mpr h,?_⟩⟩
      · exact fun hv' => hn (ball_step hv' h)
      · exact fun hz' => hn (ball_next hz')
    calc
      _ ≤ ((layer E w r).biUnion f).card := card_le_card sub
      _ ≤ 2 * (layer E w r).card := union_bound (fun _ hv => forward he hd hv)
      _ ≤ 2 * (3 * 2 ^ r) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

theorem ball_bound (he : E.Simple) (hd : ∀ i, E.deg i ≤ 3) (w : V) (r : ℕ) :
    (ball E w r).card + 2 ≤ 3 * 2 ^ r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    have eq : (layer E w r).card + (ball E w r).card = (ball E w (r+1)).card :=
      card_sdiff_add_card_eq_card ball_next
    have := layer_bound he hd w r
    rw [pow_succ]
    omega

end Cubic.Stability.Packing
