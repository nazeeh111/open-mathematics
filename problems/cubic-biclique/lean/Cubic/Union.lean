import Cubic.UnionFactor
import Cubic.PackingDefs
import Cubic.BicGraph

/-!
# Equality for unions of K₃,₃ components

The active vertices carry counting measure. After factoring out a component,
its six vertices become isolated and are given a measure of mass one. Each
step therefore contributes the same graph partition function, even for
signed interactions.
-/

noncomputable section
namespace Cubic.Stability

open Finset Edges

variable {V S : Type*} [DecidableEq V] {E : Edges V} {A B P : Finset V}

namespace UnionProof

/-- All edge endpoints lie in the active set. -/
def Supported (E : Edges V) (P : Finset V) : Prop :=
  ∀ u v, E.Adj u v → u ∈ P ∧ v ∈ P

private lemma Block.closed (h : Block E A B) {u v : V} (hu : u ∈ A ∪ B)
    (ha : E.Adj u v) : v ∈ A ∪ B := by
  rcases mem_union.mp hu with hu | hu
  · exact mem_union_right _ ((h.left u hu v).mp ha)
  · exact mem_union_left _ ((h.right u hu v).mp ha)

private lemma Block.subset (h : Block E A B) (hp : Supported E P)
    (ha : A.Nonempty) (hb : B.Nonempty) : A ∪ B ⊆ P := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · exact (hp v b ((h.left v hv b).mpr hb)).1
  · exact (hp v a ((h.right v hv a).mpr ha)).1

private lemma Supported.outside (hp : Supported E P) (T : Finset V) :
    Supported (Cubic.outside E T) (P \ T) := by
  intro u v ha
  have he : E.Adj u v := ha.mono (filter_subset _ _)
  obtain ⟨hu,hv⟩ := hp u v he
  rcases ha with ha | ha
  · obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ha
    exact ⟨mem_sdiff.mpr ⟨hu,h₁⟩, mem_sdiff.mpr ⟨hv,h₂⟩⟩
  · obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ha
    exact ⟨mem_sdiff.mpr ⟨hu,h₂⟩, mem_sdiff.mpr ⟨hv,h₁⟩⟩

variable [Fintype V]

private lemma Block.nbr_outside (h : Block E A B) {u : V} (hu : u ∉ A ∪ B) :
    (outside E (A ∪ B)).nbr u = E.nbr u := by
  ext v
  rw [mem_nbr, mem_nbr]
  refine ⟨fun ha => ha.mono (filter_subset _ _), fun ha => ?_⟩
  have hv : v ∉ A ∪ B := fun hv => hu (h.closed hv ha.symm)
  rcases ha with ha | ha
  · exact Or.inl (mem_filter.mpr ⟨ha, hu, hv⟩)
  · exact Or.inr (mem_filter.mpr ⟨ha, hv, hu⟩)

/-- A vertex outside the removed component keeps both classes of its own
component. Neither class can have a vertex in the removed one. -/
private lemma Block.preserve (h : Block E A B) {u : V} (hu : u ∉ A ∪ B)
    (hk : InK33 E u) : InK33 (outside E (A ∪ B)) u := by
  obtain ⟨C,D,huc,hc,hd,hsep,hl,hr⟩ := hk
  have right (d : V) (hD : d ∈ D) : d ∉ A ∪ B := by
    have ha : E.Adj u d := mem_nbr.mp (by rw [hl u huc]; exact hD)
    exact fun h' => hu (h.closed h' ha.symm)
  obtain ⟨d,hD⟩ := card_pos.mp (show 0 < D.card by rw [hd]; decide)
  have left (c : V) (hC : c ∈ C) : c ∉ A ∪ B := by
    have ha : E.Adj d c := mem_nbr.mp (by rw [hr d hD]; exact hC)
    exact fun h' => right d hD (h.closed h' ha.symm)
  exact ⟨C,D,huc,hc,hd,hsep,
    fun c hC => (h.nbr_outside (left c hC)).trans (hl c hC),
    fun e hE => (h.nbr_outside (right e hE)).trans (hr e hE)⟩

private noncomputable def active (P : Finset V) (ν : S → ℝ) (v : V) : S → ℝ :=
  if v ∈ P then fun _ => 1 else ν

variable [Fintype S] {H : Matrix S S ℝ} {ν : S → ℝ}

private lemma peel (he : E.Simple) (hs : ∀ i j, H i j = H j i) (hν : ∑ i, ν i = 1)
    (h : Block E A B) (ha : A.card = 3) (hb : B.card = 3) (hp : A ∪ B ⊆ P) :
    part E H (active P ν) = Z K33 H *
      part (outside E (A ∪ B)) H (active (P \ (A ∪ B)) ν) := by
  have hA : ∀ a ∈ A, active P ν a = fun _ => 1 :=
    fun _ h' => if_pos (hp (mem_union_left _ h'))
  have hB : ∀ b ∈ B, active P ν b = fun _ => 1 :=
    fun _ h' => if_pos (hp (mem_union_right _ h'))
  have hm : (fun v => if v ∈ A ∪ B then ν else active P ν v) =
      active (P \ (A ∪ B)) ν := by
    funext v
    by_cases hv : v ∈ A ∪ B
    · simp only [active, mem_sdiff, hv, if_true, not_true_eq_false, and_false, if_false]
    · simp only [active, mem_sdiff, hv, if_false, not_false_eq_true, and_true]
  rw [factor_block he hs hν h _ _ _ hA hB, ha, hb, Z_K33, hm]

private lemma active_empty (H : Matrix S S ℝ) (hν : ∑ i, ν i = 1) (hp : Supported E ∅) :
    part E H (active ∅ ν) = 1 := by
  have he : E = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e hh
    exact not_mem_empty _ (hp e.1 e.2 (Or.inl hh)).1
  simp only [he, part, prod_empty, mul_one, active, not_mem_empty, if_false]
  rw [← Fintype.prod_sum (fun (_ : V) i => ν i)]
  simp [hν]

lemma active_power (he : E.Simple) (hs : ∀ i j, H i j = H j i)
    (hν : ∑ i, ν i = 1) (hp : Supported E P) (hk : ∀ v ∈ P, InK33 E v) :
    part E H (active P ν) ^ 6 = Z K33 H ^ P.card := by
  induction hn : P.card using Nat.strong_induction_on generalizing E P with
  | h n ih =>
    rcases P.eq_empty_or_nonempty with hP | hP
    · subst P
      rw [active_empty H hν hp, one_pow, ← hn, card_empty, pow_zero]
    obtain ⟨w,hw⟩ := hP
    obtain ⟨A,B,hwA,ha,hb,hd,hl,hr⟩ := hk w hw
    have h : Block E A B := ⟨hd,
      fun a h' b => by rw [← mem_nbr, hl a h'],
      fun b h' a => by rw [← mem_nbr, hr b h']⟩
    have sub := h.subset hp ⟨w,hwA⟩ (card_pos.mp (by rw [hb]; decide))
    have sz : (P \ (A ∪ B)).card + 6 = n := by
      have six : (A ∪ B).card = 6 := by rw [card_union_of_disjoint hd, ha, hb]
      rw [← six, card_sdiff_add_card_eq_card sub, hn]
    have lt : (P \ (A ∪ B)).card < n := by omega
    have hnext : ∀ v ∈ P \ (A ∪ B), InK33 (outside E (A ∪ B)) v := by
      intro v hv
      obtain ⟨hv,hout⟩ := mem_sdiff.mp hv
      exact h.preserve hout (hk v hv)
    rw [peel he hs hν h ha hb sub, mul_pow,
      ih _ lt (E := outside E (A ∪ B)) (he.mono (filter_subset _ _)) (hp.outside _) hnext rfl,
      ← pow_add, add_comm, sz]

lemma all_vertices (hu : outsideCount E = 0) : ∀ w, InK33 E w := by
  classical
  intro w
  by_contra hw
  have hp : 0 < outsideCount E := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w,hw⟩⟩
  exact hp.ne' hu

end UnionProof

/-- Every component is K₃,₃, so the normalized power identity holds for
every symmetric interaction. No sign or rank restriction is needed. -/
theorem union_eq {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    {E : Edges V} {H : Matrix S S ℝ} (he : E.Simple) (hs : ∀ i j, H i j = H j i) (hu : outsideCount E = 0) :
    Z E H ^ 6 = Z K33 H ^ Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · rcases isEmpty_or_nonempty V with hV | hV
    · have hE : E = ∅ := by
        ext e
        exact isEmptyElim e.1
      simp [hE, Z, part]
    · have hz : Z E H = 0 := by simp [Z, part]
      have hk : Z K33 H = 0 := by simp [Z, part]
      rw [hz, hk, zero_pow (by decide : (6 : ℕ) ≠ 0), zero_pow Fintype.card_ne_zero]
  · let s := Classical.choice hS
    let ν : S → ℝ := fun i => if i = s then 1 else 0
    have hν : ∑ i, ν i = 1 := by simp [ν]
    have hp : UnionProof.Supported E univ := fun u v _ => ⟨mem_univ u, mem_univ v⟩
    have ha : UnionProof.active (univ : Finset V) ν = fun _ _ => (1 : ℝ) := by
      funext v
      simp [UnionProof.active]
    have hz := UnionProof.active_power he hs hν hp (fun w _ => UnionProof.all_vertices hu w)
    rw [ha, card_univ] at hz
    exact hz

end Cubic.Stability
