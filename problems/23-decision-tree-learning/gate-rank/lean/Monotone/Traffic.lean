import Monotone.Slot

/-! Transfer from edited words on the Boolean cube. Each source word
is recovered from the target and the set of changed positions. -/
namespace CubeTree.Traffic
open Finset
variable {I : Type} [Fintype I]

def delta (x y : I → Bool) := univ.filter (fun i => x i ≠ y i)

theorem recover {x y z : I → Bool} (eq : delta x z = delta y z) : x = y := by
  funext i
  have h : x i ≠ z i ↔ y i ≠ z i := by
    have e : i ∈ delta x z ↔ i ∈ delta y z := by rw [eq]
    simpa [delta] using e
  cases a : x i <;> cases b : y i <;> cases c : z i <;> simp_all

theorem volume (source bad deep : Finset (I → Bool))
    (change : (I → Bool) → (I → Bool)) (ball : Finset (Finset I))
    (edits : ∀ x ∈ source, delta x (change x) ∈ ball)
    (out : ∀ x ∈ source, change x ∈ bad ∨ change x ∈ deep) :
    source.card ≤ (bad.card + deep.card) * ball.card := by
  let code := fun x => (change x, delta x (change x))
  have inj : Set.InjOn code ↑source := by
    intro x _ y _ eq
    have h : change x = change y := congrArg Prod.fst eq
    have f : delta x (change x) = delta y (change y) := congrArg Prod.snd eq
    rw [h] at f
    exact recover f
  have sub : ∀ x ∈ source, code x ∈ (bad ∪ deep) ×ˢ ball :=
    fun x hx => mem_product.mpr ⟨mem_union.mpr (out x hx),edits x hx⟩
  have le := card_le_card_of_injOn code sub inj
  rw [card_product] at le
  exact le.trans (Nat.mul_le_mul_right _ (card_union_le _ _))

omit [Fintype I] in
theorem total_work (stages : Finset I) (active : I → ℕ) (probes : I → ℕ)
    (R m U : ℕ) (charge : ∀ i ∈ stages, R ≤ probes i ∨ m ≤ active i)
    (cost : ∀ i ∈ stages, active i * U ≤ probes i) :
    stages.card * min R (m*U) ≤ ∑ i ∈ stages, probes i := by
  calc
    _ = ∑ _ ∈ stages, min R (m*U) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rcases charge i hi with a|b
      · exact (min_le_left _ _).trans a
      · exact (min_le_right _ _).trans ((Nat.mul_le_mul_right U b).trans (cost i hi))

end CubeTree.Traffic
