import Direct.NormalSearch
import Direct.General

/-!
General CNF search, now starting with explicit DNF or CNF hypotheses.
The dimension and sampler precede all formulas at a fixed length.
The only hardness assumption appears in the paper's time interpretation.
-/
open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section
namespace Direct.Normal
open Numeric Chain

set_option synthInstance.maxSize 9000
set_option maxHeartbeats 2400000

variable {L r v b : ℕ} {s : Parameters} {E : s.Vectors (2*L+1)}
    (F : Formula L) (e : Numbering F)

def solve (π : Parameters.Protocol E (compiled F e)) {k : ℕ}
    (P : Fin (2^k) → Program s.n) (r : ℕ) (z : s.Tapes (Fin (2^k))) :
    Option (Fin L → Bit) := (both π P r z).map (decode F e)

def Success (E : s.Vectors (2*L+1)) (F : Formula L) (e : Numbering F) (r v b : ℕ) :=
  Nonempty (Parameters.Protocol E (compiled F e)) ∧
  ∀ π : Parameters.Protocol E (compiled F e), ∀ k : ℕ,
    Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
    ∀ u : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
    ∀ P : Fin (2^k) → Program s.n,
      (∀ z x, solve F e π P r (u z) = some x → Holds F x) ∧
      (Program.qualifies P r → (∃ x, Holds F x) →
        22 * Fintype.card (s.SeedSpace v b k) ≤
          27 * count (fun z => (solve F e π P r (u z)).isSome))

theorem project_search (h : Interactive E (compiled F e) r v b) :
    Success E F e r v b := by
  refine ⟨h.1,fun π k => ?_⟩
  obtain ⟨fair,ok⟩ := h.2 π k
  refine ⟨fair,fun u P => ?_⟩
  obtain ⟨safe,estimate⟩ := ok u P
  constructor
  · intro z x hit
    unfold solve at hit
    cases result : both π P r (u z) with
    | none => simp [result] at hit
    | some y =>
      rw [result] at hit
      change some (decode F e y) = some x at hit
      rw [← Option.some.inj hit]
      exact project F e y (safe z _ result)
  · rintro good ⟨x,hx⟩
    have events : (fun z => (solve F e π P r (u z)).isSome) =
        (fun z => (both π P r (u z)).isSome) := by
      funext z
      unfold solve
      cases both π P r (u z) <;> rfl
    rw [events]
    exact estimate good ⟨_,lift F e x hx⟩

theorem uniform (r d : ℕ) :
    ∃ L₀, ∀ L ≥ L₀, ∃ (s : Parameters) (v b a : ℕ) (E : s.Vectors (2*L+1)),
      Scale (2*L+1) (r+1) s v b a ∧
      (∀ x y i, E (x+y) i = E x i + E y i) ∧ Parameters.Correctable E ∧
      Nat.log 2 s.n * Nat.log 2 L ≤ (timeFactor * 3)*L ∧
      Below L s.n d ∧
      ∀ F : Formula L, Nonempty (Numbering F) ∧
        ∀ e : Numbering F, Success E F e (leafExponent r s.n) v b := by
  obtain ⟨L₀,all⟩ := Direct.uniform_cnf (r+1) d
  refine ⟨L₀,?_⟩
  intro L long
  obtain ⟨s,v,b,a,E,scale,linear,code,price,cost,_⟩ := all L long
  refine ⟨s,v,b,a,E,scale,linear,code,price,cost,?_⟩
  intro F
  exact ⟨numbering F,fun e => project_search F e (from_scale scale code (few L) _)⟩

end Direct.Normal
