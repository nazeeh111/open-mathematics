import Direct.CompareBoxes

/-! An exponential moment over all pivotal edges from one injection. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def border (t : DT I) :=
  (univ : Finset (I × Input I)).filter fun p => edge t p.1 p.2

abbrev Ticket (I : Type) := Σ _ : I × Input I, Finset I

def marked (t : DT I) : Finset (Ticket I) :=
  (border t).sigma fun p => (swings t p.1 p.2).powerset

def writePair (t : DT I) (u : Ticket I) : (ℕ × ℕ) × Input I :=
    ((addr u.1.2 t, addr (atBit u.1.2 u.1.1 true) t),flipSet u.1.2 u.2)

theorem separate (t : DT I) : Set.InjOn (writePair t) (↑(marked t)) := by
  rintro ⟨⟨j,x⟩,U⟩ hu ⟨⟨k,y⟩,V⟩ hv same
  have xu := mem_sigma.mp hu
  have yv := mem_sigma.mp hv
  have hx : edge t j x := (mem_filter.mp xu.1).2
  have hy : edge t k y := (mem_filter.mp yv.1).2
  have h : samePair t j k x y :=
    ⟨congrArg Prod.fst (congrArg Prod.fst same),congrArg Prod.snd (congrArg Prod.fst same)⟩
  obtain rfl := direction hx h
  obtain ⟨rfl,rfl⟩ := unmask hx hy h (mem_powerset.mp xu.2) (mem_powerset.mp yv.2)
    (congrArg Prod.snd same)
  rfl

/-- Unnormalized exponential moment on all increasing edges.
The swing set includes the tested coordinate. No monotonicity
hypothesis is needed if only increasing edges are counted. -/
theorem exponential (t : DT I) :
    (∑ p ∈ border t, 2^(swings t p.1 p.2).card) ≤
      (locations t false).card * (locations t true).card * 2^(Fintype.card I) := by
  let target := ((locations t false) ×ˢ (locations t true)) ×ˢ (univ : Finset (Input I))
  have rng : ∀ u ∈ marked t, writePair t u ∈ target := by
    intro u hu
    have hx : edge t u.1.1 u.1.2 := (mem_filter.mp (mem_sigma.mp hu).1).2
    exact mem_product.mpr ⟨mem_product.mpr ⟨location hx.2.1,location hx.2.2⟩,mem_univ _⟩
  have v := card_le_card_of_injOn _ rng (separate t)
  simpa only [target,marked,card_product,card_univ,Input,Fintype.card_fun,Fintype.card_bool,
    card_sigma,card_powerset] using v

end Direct.Compare
