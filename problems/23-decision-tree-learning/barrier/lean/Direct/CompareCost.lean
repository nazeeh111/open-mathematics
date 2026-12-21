import Direct.CompareSwap

/-! A leaf bound in terms of certificate-specific order defects. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]
variable {L : Type} [Fintype L]

def limited (f : Labels I) (K : Bool → ListOf I) (π : I → ℕ) (d : ℕ) : Prop :=
  ∀ b C j, C ∈ K b → lastAt π C j →
    (penalty f b (prefixSet π j) C j).card ≤ d

/-- Decode a leaf having a fixed signed minterm from a subset of the
failed swaps for just that minterm. The set depends on the last member. -/
theorem fiber {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ} {d : ℕ}
    (up : Monotone f) (inj : Function.Injective π) (cost : limited f K π d)
    (m : L → Mark I) (live : ∀ x, regular (m x) f K π)
    (apart : ∀ x y, x ≠ y → disagree (m x) (m y))
    (p : Bool × Finset I) :
    (univ.filter fun x => signature (m x) = p).card ≤ 2^d := by
  let block := univ.filter fun x => signature (m x) = p
  by_cases a : block.Nonempty
  · obtain ⟨x,hx⟩ := a
    have e1 := (mem_filter.mp hx).2
    let z := penalty f (m x).label (prefixSet π (m x).last) (m x).cert (m x).last
    have size : z.card ≤ d :=
      cost _ _ _ (live x).1.seen (sorted_last (live x) up)
    have cover : block.card ≤ z.powerset.card := by
      apply card_le_card_of_injOn (fun t => extras (m t))
      · intro y hy
        have eq := ((mem_filter.mp hy).2).trans e1.symm
        have same : (m y).cert = (m x).cert := congrArg Prod.snd eq
        have lab : (m y).label = (m x).label := congrArg Prod.fst eq
        have top := sorted_last (live y) up
        rw [same] at top
        have en := last_unique inj top (sorted_last (live x) up)
        have h := miss (live y) up
        rw [lab,en,same] at h
        exact mem_powerset.mpr h
      intro u hu v hv ex
      by_contra ne
      have eq := ((mem_filter.mp hu).2).trans (mem_filter.mp hv).2.symm
      exact extras_ne (live u) (live v) (apart u v ne) eq ex
    rw [card_powerset] at cover
    exact cover.trans (Nat.pow_le_pow_right (by decide) size)
  change block.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp a]

theorem sorted_bound {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ} {d : ℕ}
    (up : Monotone f) (inj : Function.Injective π) (cost : limited f K π d)
    (m : L → Mark I) (live : ∀ x, regular (m x) f K π)
    (apart : ∀ x y, x ≠ y → disagree (m x) (m y))
    {t : DT I} (tree : realizes t f) : Fintype.card L ≤ 2^d * t.leaves := by
  rw [← card_univ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (terms_bound tree))
  exact card_le_mul_card_image_of_maps_to (f := fun x => signature (m x))
    (fun x _ => mem_filter.mpr ⟨mem_univ _,(live x).1.term⟩) _
    (fun p _ => fiber up inj cost m live apart p)

end Direct.Compare
