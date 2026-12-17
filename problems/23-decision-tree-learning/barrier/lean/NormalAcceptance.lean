import Direct.NormalLength

/-! State the search and rate guarantees directly on general CNF.
This file consumes the normal-form reduction. The proof does not import this file. -/

open Finset UniformBarrier UniformBarrier.Validation Direct Direct.Chain Direct.Normal
open scoped Classical
namespace CheckNormal

set_option synthInstance.maxSize 9000
set_option maxHeartbeats 2400000

def Truth {L : ℕ} (F : Formula L) (x : Fin L → Bit) : Prop :=
  ∀ i, ∃ j, x (F.literal i j).1 = (F.literal i j).2

/-- True on the union is DNF. False on it is CNF. -/
def Accurate {n k : ℕ} (P : Fin (2^k) → Program n) (r : ℕ) :=
  ∀ f : (Fin n → Bool) → Bool,
    2 * (univ.filter fun x => f x = true).card = 2^n →
    (∃ t : UniformBarrier.Tree (Fin n), t.leaves ≤ n ∧ ∀ x, t.run x = f x) →
    2 * Fintype.card (Fin (2^k)) ≤ 3 * (univ.filter fun j =>
      ∃ h : Form (Fin n), Program.response f (P j) (n^r) = some h ∧
        h.terms.length ≤ n^r ∧ n * (univ.filter fun x : Fin n → Bool =>
          (if ∃ t ∈ h.terms, ∀ i ∈ t.keys, x i = t.value i
           then h.label else !h.label) ≠ f x).card ≤ 2^n).card

theorem represents {n k : ℕ} (P : Fin (2^k) → Program n) (r : ℕ) :
    Accurate P r → Program.qualifies P r := by
  intro good f bal tree
  refine (good f bal tree).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro j hj
  obtain ⟨t,ret,len,err⟩ := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,t,ret,len,le_trans (Nat.mul_le_mul_left _ ?_) err⟩
  apply card_le_card
  intro x hx
  have e := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases hit : ∃ b ∈ t.terms, ∀ i ∈ b.keys, x i = b.value i
  · rw [if_pos hit]
    unfold Form.run at e
    rwa [if_pos (show t.active x from hit)] at e
  rw [if_neg hit]
  unfold Form.run at e
  rwa [if_neg (show ¬t.active x from hit)] at e

def Claim (r d : ℕ) : Prop :=
  ∃ L₀, ∀ L ≥ L₀,
    ∃ (s : Parameters) (v b : ℕ) (E : s.Vectors (2*L+1)),
      (∃ t : ℕ, s.n = 2^t) ∧
      Nat.log 2 s.n * Nat.log 2 L ≤ (Direct.Numeric.timeFactor * 3)*L ∧
      (∃ w : ℕ, (s.n*L)^d ≤ 2^w ∧ w^4 * (Nat.log 2 L + 1)^3 < L^4) ∧
      Direct.Numeric.Sizes (2*L+1) s ∧
      ∀ F : Formula L, (∑ i, F.width i) = L ∧ Nonempty (Numbering F) ∧
      ∀ e : Numbering F,
        (∀ x, Truth F x ↔ ∃ y, decode F e y = x ∧
          ∀ i : Fin (L+2), Sat (compiled F e i) y) ∧
        Nonempty (Parameters.Protocol E (compiled F e)) ∧
        ∀ π : Parameters.Protocol E (compiled F e), ∀ k : ℕ,
          Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
          ∀ u : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
          ∀ P : Fin (2^k) → Program s.n,
            let a := r + Nat.log 2 (Nat.log 2 s.n) / 2^28
            let find := fun z => (both π P a (u z)).map (decode F e)
            (∀ z x, find z = some x → Truth F x) ∧
            (Accurate P a → (∃ x, Truth F x) →
              22 * Fintype.card (s.SeedSpace v b k) ≤
                27 * (univ.filter fun z => (find z).isSome = true).card)

theorem accepted (r d : ℕ) : Claim r d := by
  obtain ⟨L₀,all⟩ := Direct.Normal.uniform r d
  refine ⟨L₀,?_⟩
  intro L large
  obtain ⟨s,v,b,a,E,scale,_,_,bound,cost,works⟩ := all L large
  refine ⟨s,v,b,E,scale.dimension,bound,cost,scale.resources,?_⟩
  intro F
  refine ⟨F.length,(works F).1,fun e => ⟨fiber F e,?_⟩⟩
  obtain ⟨existsInstance,ok⟩ := (works F).2 e
  refine ⟨existsInstance,fun π k => ?_⟩
  obtain ⟨fair,go⟩ := ok π k
  refine ⟨fair,fun u P => ?_⟩
  obtain ⟨valid,rate⟩ := go u P
  exact ⟨valid,fun good => rate (represents P _ good)⟩

#print axioms accepted
#print axioms Direct.Normal.overlap
#print axioms Direct.Normal.capture
#print axioms Direct.Normal.Program.same_history
#print axioms Direct.Normal.count_checks
#print axioms Direct.Normal.uniform

end CheckNormal
