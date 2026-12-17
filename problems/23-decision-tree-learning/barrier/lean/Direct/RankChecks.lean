import Direct.CodeShape

/-! A small set of positions enforces code membership of every
predicted word on a low-dimensional space. The actual comparison word
may agree only on those positions. -/

open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {m N l J : ℕ} {E : Hom m N}

def matching (E : Hom m N) (Z : Hom J N) (S : Finset (Fin N)) :
    Submodule Bit (Word J) where
  carrier := {y | Possible E (Z y) S}
  zero_mem' := ⟨0,fun _ _ => by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro y z ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v,fun i hi => ?_⟩
    rw [map_add,map_add,Pi.add_apply,Pi.add_apply,hu i hi,hv i hi]
  smul_mem' := by
    rintro c y ⟨u,hu⟩
    refine ⟨c • u,fun i hi => ?_⟩
    rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,hu i hi]

theorem enough_checks (code : Shape E l) (Z : Hom J N)
    (n : ℕ) (W : Submodule Bit (Word J)) (bd : Module.finrank Bit W ≤ n) :
    ∃ S : Finset (Fin N), S.card ≤ n*l ∧
      ∀ y ∈ W, Possible E (Z y) S → Z y ∈ LinearMap.range E := by
  induction n generalizing W with
  | zero =>
    have eq : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    refine ⟨∅,by simp,?_⟩
    intro y hy _
    rw [eq,Submodule.mem_bot] at hy
    rw [hy,map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    by_cases ok : ∀ y ∈ W, Z y ∈ LinearMap.range E
    · exact ⟨∅,by simp,fun y h _ => ok y h⟩
    push_neg at ok
    obtain ⟨y,hy,wrong⟩ := ok
    have bad : ¬∀ S : Finset (Fin N), S.card ≤ l → Possible E (Z y) S :=
      fun h => wrong (code.close _ h)
    push_neg at bad
    obtain ⟨R,size,no⟩ := bad
    have smaller : W ⊓ matching E Z R < W :=
      lt_iff_le_not_le.mpr ⟨inf_le_left,fun rev => no (rev hy).2⟩
    have rank := Submodule.finrank_lt_finrank_of_lt smaller
    obtain ⟨S,short,inside⟩ := ih (W ⊓ matching E Z R) (by omega)
    refine ⟨S ∪ R,?_,?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add short size)
    rintro v hv ⟨x,hx⟩
    exact inside v ⟨hv,x,fun i hi => hx i (mem_union_right _ hi)⟩
      ⟨x,fun i hi => hx i (mem_union_left _ hi)⟩

theorem checks (code : Shape E l) (Z : Hom J N) :
    ∃ S : Finset (Fin N), S.card ≤ J*l ∧
      ∀ y, Possible E (Z y) S → Z y ∈ LinearMap.range E := by
  obtain ⟨S,size,all⟩ := enough_checks code Z J ⊤ (by simp [Word,Module.finrank_pi])
  exact ⟨S,size,fun y => all y Submodule.mem_top⟩

end Direct.Parity
