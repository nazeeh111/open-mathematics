import Direct.SweepCost

/-! One fixed representative per count pair, at positive integer prices. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

variable {F : Finset (Finset I)} {p q : ℕ}

def takeSet (F : Finset (Finset I)) : Finset I :=
  if h : F.Nonempty then Classical.choose h else ∅

theorem taken (h : F.Nonempty) : takeSet F ∈ F := by
  rw [takeSet, dif_pos h]
  exact Classical.choose_spec h

def bucket (F : Finset (Finset I)) (U V : Finset I) (a b : ℕ) :=
  F.filter fun X => (X ∩ U).card = a ∧ (X ∩ V).card = b

def first (F : Finset (Finset I)) (U V : Finset I) (p q : ℕ) :=
  takeSet (F.filter fun X => ∀ Y ∈ F, cost U V p q X ≤ cost U V p q Y)

def winner (F : Finset (Finset I)) (U V : Finset I) (p q : ℕ) :=
  let X := first F U V p q
  takeSet (bucket F U V (X ∩ U).card (X ∩ V).card)

theorem first_ok (h : F.Nonempty) (U V : Finset I) (p q : ℕ) :
    first F U V p q ∈ F ∧
    ∀ Y ∈ F, cost U V p q (first F U V p q) ≤ cost U V p q Y := by
  obtain ⟨X, a, b⟩ := exists_min_image F (cost U V p q) h
  have n : (F.filter fun T => ∀ Y ∈ F, cost U V p q T ≤ cost U V p q Y).Nonempty :=
    ⟨X,mem_filter.mpr ⟨a,b⟩⟩
  exact mem_filter.mp (taken n)

theorem winner_ok (h : F.Nonempty) (U V : Finset I) (p q : ℕ) :
    let R := winner F U V p q
    R ∈ F ∧ (∀ Y ∈ F, cost U V p q R ≤ cost U V p q Y) ∧
    R = takeSet (bucket F U V (R ∩ U).card (R ∩ V).card) := by
  let X := first F U V p q
  have w := first_ok h U V p q
  have n : (bucket F U V (X ∩ U).card (X ∩ V).card).Nonempty :=
    ⟨X, mem_filter.mpr ⟨w.1, rfl, rfl⟩⟩
  obtain ⟨m, e₁, e₂⟩ := mem_filter.mp (taken n)
  change (winner F U V p q ∩ U).card = (X ∩ U).card at e₁
  change (winner F U V p q ∩ V).card = (X ∩ V).card at e₂
  dsimp only
  refine ⟨m, fun Y y => ?_, ?_⟩
  · unfold cost
    rw [e₁, e₂]
    exact w.2 Y y
  · rw [e₁, e₂]
    rfl

def base (U : Finset I) := U.card + 1
def scale (U : Finset I) := base U * base U
def last (U V : Finset I) := scale U * (V.card+1)
def route (F : Finset (Finset I)) (U V : Finset I) :=
  ((range (last U V + 1)).filter fun p => base U ≤ p).image
    fun p => winner F U V p (scale U)

theorem scale_large (U : Finset I) : U.card < scale U := by
  have pos : 0 < base U := Nat.succ_pos _
  exact Nat.le_mul_of_pos_right _ pos

theorem order (U V : Finset I) : base U ≤ last U V :=
  Nat.le_trans (scale_large U) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem visited (F : Finset (Finset I)) (V : Finset I)
    (low : base U ≤ p) (high : p ≤ last U V) :
    winner F U V p (scale U) ∈ route F U V :=
  mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le high),low⟩,rfl⟩

theorem in_route (h : F.Nonempty) (a : R ∈ route F U V) :
    R ∈ F ∧ (∃ p > 0, ∀ Y ∈ F, cost U V p (scale U) R ≤ cost U V p (scale U) Y) ∧
    R = takeSet (bucket F U V (R ∩ U).card (R ∩ V).card) := by
  obtain ⟨p, m, rfl⟩ := mem_image.mp a
  obtain ⟨m₁,m₂,m₃⟩ := winner_ok h U V p (scale U)
  exact ⟨m₁, ⟨p, Nat.lt_of_lt_of_le (Nat.succ_pos _) (mem_filter.mp m).2, m₂⟩,m₃⟩

theorem distinct_counts (h : F.Nonempty) (a : R ∈ route F U V)
    (b : S ∈ route F U V) (e : (R ∩ U).card = (S ∩ U).card ∨
      (R ∩ V).card = (S ∩ V).card) : R = S := by
  obtain ⟨mr, ⟨p, hp, op⟩, er⟩ := in_route h a
  obtain ⟨ms, ⟨t, ht, ot⟩, es⟩ := in_route h b
  have x := op S ms
  have y := ot R mr
  have hv : 0 < scale U := Nat.lt_of_le_of_lt (Nat.zero_le _) (scale_large U)
  unfold cost at x y
  rcases e with l|r
  · rw [l] at x y
    have r := Nat.eq_of_mul_eq_mul_left hv
      (le_antisymm (Nat.le_of_add_le_add_left x) (Nat.le_of_add_le_add_left y))
    rw [l, r] at er
    exact er.trans es.symm
  · rw [r] at x y
    have l := le_antisymm
      (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right x) hp)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right y) ht)
    rw [l,r] at er
    exact er.trans es.symm

end Direct.Sweep
