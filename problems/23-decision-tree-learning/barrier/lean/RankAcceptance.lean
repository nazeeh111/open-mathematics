import Direct.RankScale

/-! An external statement of the sample space, the selected tests and
their joint list limit. The second theorem supplies tensor codes for
all sufficiently large message lengths. -/

open Finset
open scoped BigOperators Classical
noncomputable section
namespace CheckRank

abbrev W (d : ℕ) := Fin d → ZMod 2
abbrev Tape (N J h g : ℕ) :=
  Fin (2*g) → Fin (8*h) → Fin (512*J) → Fin N × Bool

def observe {N J h g : ℕ} (z : Tape N J h g) (x : W N) (i : Fin (2*g)) : W (8*h) :=
  fun j => ∑ p, if (z i j p).2 then x (z i j p).1 else 0

def Good {m N J h g : ℕ} (E : W m →ₗ[ZMod 2] W N) (z : Tape N J h g) :=
  ∀ d ≤ J, ∀ V : W d →ₗ[ZMod 2] W m, Function.Injective V →
    ∀ (T : ℕ) (B : Finset (Fin (2*g))) (L : Fin (2*g) → Finset (W (8*h))),
      B.card ≤ g → (∀ i ∉ B, (L i).card ≤ T) →
      ∃ S : Finset (Fin (2*g)), S.card ≤ 3*(Nat.log 2 J+1) ∧ (∀ i ∈ S, i ∉ B) ∧
        (univ.filter fun x : W m => (∃ y, V y = x) ∧
          ∀ i ∈ S, observe z (E x) i ∈ L i).card ≤ 2^(4*T)

def Statement {m N : ℕ} (E : W m →ₗ[ZMod 2] W N) :=
  ∀ J h g : ℕ, 8*N ≤ h*g → 8 ≤ h → 4 ≤ g → J ≤ h →
    2^N * (univ.filter fun z : Tape N J h g => ¬Good E z).card ≤ Fintype.card (Tape N J h g)

open Direct.Parity

theorem accepted {m N : ℕ} (E : W m →ₗ[ZMod 2] W N)
    (positive : 0 < N) (fit : m ≤ N)
    (distance : ∀ x, x ≠ 0 → N ≤ 128 * (univ.filter fun i => E x i ≠ 0).card) :
    Statement E := by
  intro J h g volume width many cap
  haveI : NeZero N := ⟨positive.ne'⟩
  have bound := uniform_rank (E := E) distance fit volume width many cap
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) bound
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra good
  apply (mem_filter.mp hz).2
  intro d small V inj T B L few limit
  obtain ⟨S,len,free,hi⟩ := compress good few L limit V inj small
  refine ⟨S,len,free,le_trans (card_le_card ?_) hi⟩
  intro x hx
  obtain ⟨_,v,adm⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _,LinearMap.mem_range.mpr v,fun i ix => ?_⟩
  have eq : measure (z i) (E x) = observe z (E x) i := by
    funext j
    change sample (z i j) (E x) = _
    rw [sample,LinearMap.sum_apply]
    apply sum_congr rfl
    intro k _
    by_cases bit : (z i j k).2 = true <;> simp [gate,bit]
  unfold admits
  rw [eq]
  exact adm _ ix

theorem supplies :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (N l v p : ℕ) (E : W m →ₗ[ZMod 2] W N),
      m ≤ N ∧ N ≤ 32*Direct.Numeric.constantFactor*m ∧ N = 2^v ∧
      p^32 ≤ N ∧ l ≤ 32*(Nat.log 2 N)*p ∧
      (∀ Z : Finset (Fin N), 128*Z.card ≤ N →
        (∀ j : Fin m, ∃ S : Finset (Fin N), S.card ≤ l ∧ (∀ i ∈ S, i ∉ Z) ∧
          ∀ x, x j = ∑ i ∈ S, E x i) ∧
        (∀ j : Fin N, ∃ S : Finset (Fin N), S.card ≤ l ∧ (∀ i ∈ S, i ∉ Z) ∧
          ∀ x, E x j = ∑ i ∈ S, E x i)) ∧
      (∀ v : W N, (∀ S : Finset (Fin N), S.card ≤ l → ∃ x, ∀ i ∈ S, E x i = v i) →
        ∃ x, E x = v) ∧ Statement E := by
  refine ⟨Direct.Numeric.cutoff 0,?_⟩
  intro m big
  obtain ⟨s⟩ := setup big
  obtain ⟨E,shape⟩ := s.tensor
  exact ⟨s.par.N,s.par.l,s.v,s.H,E,shape.room,s.length,s.cal.points,s.axis,s.locality,fun Z few =>
    ⟨shape.message Z few,shape.coordinate Z few⟩,
    fun _ localValues => LinearMap.mem_range.mp (shape.close _ localValues),
    accepted E s.positive shape.room shape.distance⟩

#print axioms accepted
#print axioms supplies
#print axioms Direct.Parity.character
#print axioms Direct.Parity.uniform_rank
#print axioms Direct.Parity.compress
#print axioms Direct.Tensor.closed
#print axioms Direct.Tensor.build

end CheckRank
