import Monotone.BoardCuts

/-! An increasing gate on the full input cube. The local requirements
are abstracted by their order and their incompatibility properties.
There is no promise that the inputs encode valid data. -/
namespace CubeTree.BoardGate

variable {X C I : Type}

structure Rules (X C I : Type) where
  low : C → X → Prop
  high : C → X → Prop
  first : C → I
  last : C → I
  diff : ∀ c, first c ≠ last c
  conflict : ∀ x c d, high c x → low d x → c = d

def gate (G : Rules X C I) (x : X) (y : I → Prop) (z : Prop) : Prop :=
  ∃ c, G.low c x ∧ (¬ G.high c x ∨ y (G.last c) ∨ (y (G.first c) ∧ z))

def matched (G : Rules X C I) (x : X) := ∃ c, G.low c x ∧ G.high c x

theorem increasing {G : Rules X C I} {x u : X} {y v : I → Prop} {z a : Prop}
    (lo : ∀ c, G.low c x → G.low c u) (hi : ∀ c, G.high c u → G.high c x)
    (vertices : ∀ i, y i → v i) (inner : z → a) :
    gate G x y z → gate G u v a := by
  rintro ⟨c,l,p⟩
  refine ⟨c,lo c l, ?_⟩
  rcases p with n|h|⟨f,s⟩
  · exact .inl (fun ok => n (hi c ok))
  · exact .inr (.inl (vertices _ h))
  · exact .inr (.inr ⟨vertices _ f,inner s⟩)

theorem section_at {G : Rules X C I} {x : X} {c : C}
    (l : G.low c x) (h : G.high c x) (y : I → Prop) (z : Prop) :
    gate G x y z ↔ y (G.last c) ∨ y (G.first c) ∧ z := by
  constructor
  · rintro ⟨d,a,b⟩
    obtain rfl := G.conflict x c d h a
    exact b.resolve_left (not_not.mpr h)
  · exact fun p => ⟨c,l,.inr p⟩

theorem unmatched {G : Rules X C I} {x : X} (bad : ¬matched G x)
    (y : I → Prop) (z : Prop) : gate G x y z ↔ ∃ c, G.low c x := by
  constructor
  · exact fun ⟨c,l,_⟩ => ⟨c,l⟩
  · exact fun ⟨c,l⟩ => ⟨c,l,.inl (fun h => bad ⟨c,l,h⟩)⟩

theorem activation (G : Rules X C I) (x : X) :
    matched G x ↔ ∃ y, gate G x y True ∧ ¬gate G x y False := by
  constructor
  · rintro ⟨c,l,h⟩
    refine ⟨fun i => G.first c = i, ?_⟩
    simp [section_at l h, G.diff c]
  · rintro ⟨y,t,f⟩
    by_contra no
    exact f ((unmatched no y False).mpr ((unmatched no y True).mp t))

theorem all_high {G : Rules X C I} {x : X}
    (valid : ∀ c, G.low c x → G.high c x) (z : Prop) :
    gate G x (fun _ => True) z ↔ matched G x := by
  constructor
  · exact fun ⟨c,l,_⟩ => ⟨c,l,valid c l⟩
  · exact fun ⟨c,l,_⟩ => ⟨c,l, .inr (.inl trivial)⟩

end CubeTree.BoardGate
