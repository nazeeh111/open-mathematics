import Direct.BandPrice

/-! Standalone consumers for the all-field simulation and the weak guarantee,
and quantitative checks for ingredients in the opposite direction. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace CheckBand
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I]

def table (K : Type) [Field K] (T : UniformBarrier.Tree I) (S : Finset I) : K :=
  if T.run (fun i => decide (i ∈ S)) then 1 else 0

def useful {K : Type} [Field K] (H : ℕ) (p : Finset I → K) (i : I) :=
  let a := fun S : Finset I => ∑ X ∈ S.powerset, (-1:K)^(S.card-X.card)*p X
  ∃ S : Finset I, i ∈ S ∧ a S ≠ 0 ∧
    ∀ Y : Finset I, a Y ≠ 0 → Y.card ≤ H*S.card

def admissible {K : Type} [Field K] (H r : ℕ) (p : Finset I → K) : UniformBarrier.Tree I → Prop
  | .leaf _ => True
  | .ask i l u => Direct.Band.height (.ask i l u) ≤ r ∨
    useful H p i ∧ admissible H r (fun S => p (S.erase i)) l ∧
                   admissible H r (fun S => p (insert i S)) u

omit [Fintype I] in
theorem from_strict {K : Type} [Field K] (H : ℕ) (p : Finset I → K) (T : UniformBarrier.Tree I)
    (ok : Direct.Band.follows H p T) : admissible H 0 p T := by
  induction T generalizing p with
  | leaf => exact trivial
  | ask i l u hl hu =>
    obtain ⟨x,y,z⟩ := ok
    exact Or.inr ⟨x,hl _ y,hu _ z⟩

omit [Fintype I] in
theorem from_tail (H r : ℕ) (p : Finset I → ℚ) (T : UniformBarrier.Tree I)
    (ok : Direct.Band.tailOK H r p T) : admissible H r p T := by
  induction T generalizing p with
  | leaf => exact trivial
  | ask i l u hl hu =>
    rcases ok with d|⟨x,y,z⟩
    · exact Or.inl d
    exact Or.inr ⟨x,hl _ y,hu _ z⟩

theorem accepted (K : Type) [Field K] (T : UniformBarrier.Tree I) (H t : ℕ)
    (h : 0 < H) (d : Direct.Band.height T < H^t) :
    ∃ L : UniformBarrier.Tree I, (∀ x, L.run x = T.run x) ∧ admissible H 0 (table K T) L ∧
      Direct.Band.height L ≤ t*Direct.Band.height T ∧
      L.leaves ≤ 2^(t*Direct.Band.height T) := by
  obtain ⟨L,eq,g,e,c⟩ := Direct.Band.simulation K T H t h d
  exact ⟨L,eq,from_strict _ _ _ g,e,c⟩

theorem weak (T : UniformBarrier.Tree I) (H t r : ℕ)
    (h : 0 < H) (a : 0 < r) (d : Direct.Band.height T < H^t*(r+1)) :
    ∃ L : UniformBarrier.Tree I, admissible H r (table ℚ T) L ∧
      Direct.Band.height L ≤ r+t*Direct.Band.height T ∧
      L.leaves ≤ 2^(r+t*Direct.Band.height T) ∧
      2*(2:ℚ)^(Fintype.card I) ≤ 2^r *
        ∑ S ∈ (univ : Finset I).powerset,
          (if table ℚ T S = table ℚ L S then (1:ℚ) else -1) := by
  obtain ⟨L,g,e,c,b⟩ := Direct.Band.prediction T H t r h a d
  have eq : Direct.Band.gap univ ∅ (Direct.Band.observe ℚ T) L =
      ∑ S ∈ (univ : Finset I).powerset,
        (if table ℚ T S = table ℚ L S then (1:ℚ) else -1) := by
    apply sum_congr rfl
    intro S _
    rw [union_empty]
    change Direct.Band.signVal (Direct.Band.observe ℚ T) S *
        Direct.Band.signVal (Direct.Band.observe ℚ L) S =
      (if Direct.Band.observe ℚ T S = Direct.Band.observe ℚ L S then 1 else -1)
    cases x : T.run (Direct.Band.point S) <;> cases y : L.run (Direct.Band.point S) <;>
      norm_num [Direct.Band.signVal,Direct.Band.observe,x,y]
  rw [eq] at b
  exact ⟨L,from_tail _ _ _ _ g,e,c,b⟩

omit [Fintype I] in
theorem storage {J : Type} [DecidableEq J] (view : J → Finset I) (P : Finset I)
    (S : Finset J) (a q : ℕ)
    (size : ∀ i ∈ S, (view i).card ≤ a)
    (few : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q*(view i ∩ view j).card ≤ a)
    (num : S.card ≤ q) (pins : ∀ i ∈ S, a ≤ 64*(P ∩ view i).card) :
    S.card*a ≤ 8192*P.card := Direct.Band.row_cost size few num pins

omit [Fintype I] [DecidableEq I] in
theorem cycle {b : ℕ} [NeZero b] (p : Direct.Band.Mixing.Law (ZMod b))
    (l : List Direct.Band.Mixing.Coin)
    (v : (b:ℚ)^4 < (l.map fun x => x.val*(1-x.val)).sum) :
    ∀ j, (b:ℚ)*(Direct.Band.Mixing.play (Equiv.addRight 1) p l).mass j ≤ 2 := by
  have h := Direct.Band.Mixing.dispersed _ (Direct.Band.Mixing.modular b) p l
    (by simpa [Direct.Band.Mixing.sumVar] using v)
  simpa [Direct.Band.Mixing.low] using h

omit [Fintype I] in
theorem ternary {K : Type} [Field K] (f : Finset I → K) (T : Finset I) (m t d : ℕ)
    (a : Direct.Band.Block I K t f T m) (large : 3^t*d < 2^t*m) :
    ¬ Direct.Band.Below (d+1) f :=
  Direct.Band.Block.large a large

theorem size (T : UniformBarrier.Tree I) (L : ℕ) :
    (univ.filter fun x : Input I => L ≤ (T.tested x).card).card * 2^L ≤
      T.leaves * Fintype.card (Input I) := Direct.Band.deep_le T L

#print axioms accepted
#print axioms weak
#print axioms storage
#print axioms cycle
#print axioms ternary
#print axioms size
#print axioms Direct.Band.not_legal
#print axioms Direct.Band.block_product
#print axioms Direct.Band.Conditional.rare
#print axioms Direct.Band.Disclosure.many_hit
#print axioms Direct.Band.price
end CheckBand
