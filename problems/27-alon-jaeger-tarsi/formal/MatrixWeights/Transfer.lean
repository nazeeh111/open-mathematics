import MatrixWeights.Extension

/-!
# Transfer from a prime-field proof to fields of a prescribed size
-/
namespace AJT
variable {F K ι : Type} [Field F] [Field K] [Fintype ι] [DecidableEq ι]

def Avoids (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] : Prop :=
  ∀ M : Matrix ι ι K, IsUnit M → ∀ a b : ι → K,
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i)

lemma via_equiv (e : F ≃+* K) (h : Avoids ι K) : Avoids ι F := by
  intro M hm a b
  let f := e.toRingHom
  let N := M.map f
  have hu : IsUnit N := by
    obtain ⟨u,hu⟩ := hm
    have em : (1 : Matrix ι ι F).map f = 1 := Matrix.map_one f (map_zero f) (map_one f)
    let Q := (↑(u⁻¹) : Matrix ι ι F).map f
    have left : N * Q = 1 := by
      unfold N Q
      rw [← Matrix.map_mul,← hu,Units.mul_inv,em]
    have right : Q * N = 1 := by
      unfold N Q
      rw [← Matrix.map_mul,← hu,Units.inv_mul,em]
    exact ⟨⟨N,Q,left,right⟩,rfl⟩
  obtain ⟨x,hx,hy⟩ := h N hu (fun i => e (a i)) (fun i => e (b i))
  refine ⟨fun i => e.symm (x i), fun i hi => hx i ?_, fun i hi => hy i ?_⟩
  · exact (e.apply_symm_apply _).symm.trans (congrArg e hi)
  · have eq := congrArg e hi
    simpa [N,f,Matrix.mulVec,dotProduct] using eq

lemma finite_char [Fintype F] :
    ∃ p : ℕ, Nat.Prime p ∧ CharP F p ∧ p ≤ Fintype.card F := by
  obtain ⟨p,h⟩ := CharP.exists F
  haveI := h
  rcases CharP.char_is_prime_or_zero F p with hp|zero
  · haveI : Fact p.Prime := ⟨hp⟩
    let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
    have le := Fintype.card_le_of_injective f f.injective
    rw [ZMod.card] at le
    exact ⟨p,hp,h,le⟩
  · subst p
    haveI : CharZero F := CharP.charP_to_charZero F
    haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact False.elim (not_finite F)

theorem nonprime [Fintype F] (hn : ¬ (Fintype.card F).Prime) : Avoids ι F := by
  obtain ⟨p,hp,hchar,le⟩ := finite_char (F := F)
  haveI := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  have lt : p < Fintype.card F := lt_of_le_of_ne le (fun eq => hn (eq ▸ hp))
  exact Coefficient.larger_than_characteristic lt

theorem any_field [Fintype F]
    (prior : ∀ p : ℕ, ∀ [Fact p.Prime], p = Fintype.card F → Avoids ι (ZMod p)) :
    Avoids ι F := by
  obtain ⟨p,hp,hchar,le⟩ := finite_char (F := F)
  haveI := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  rcases lt_or_eq_of_le le with h|h
  · exact Coefficient.larger_than_characteristic h
  let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,(ZMod.card p).trans h⟩
  exact via_equiv (RingEquiv.ofBijective f bij).symm (prior p h)

#print axioms nonprime
#print axioms any_field
end AJT
