import Direct.PoolInfluence
import Direct.PoolLaw

/-! The marks are chosen once, before the input, prescription
and set of rows. State the conclusions in terms of physical bits. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
namespace CheckPool

def Goal (I J G : Type) [DecidableEq I] [DecidableEq J] [AddCommGroup G]
    (d N : ℕ) (L : Finset J) (R : J → Finset I) (S : Finset I) : Prop :=
  ∃ B ⊆ L, d*B.card ≤ 5*S.card ∧
  ∀ A ⊆ L \ B, A.card ≤ N → ∀ (x : I → G) (b : J → G),
  ∃ y : I → G,
    (∀ i, (i ∈ S ∨ (∃ j ∈ B, i ∈ R j) ∨ (∀ j ∈ A, i ∉ R j)) → y i = x i) ∧
    ∀ j ∈ A, ∑ i ∈ R j, y i = b j

theorem accepted (I J G : Type) [DecidableEq I] [DecidableEq J] [AddCommGroup G]
    (d N : ℕ) (L : Finset J) (R : J → Finset I) (S : Finset I)
    (pos : 0 < d) (many : 0 < N) (width : ∀ j ∈ L, (R j).card ≤ d)
    (growth : ∀ A ⊆ L, A.card ≤ N → 31*(d*A.card) ≤ 32*(A.biUnion R).card)
    (small : 8*S.card ≤ d*N) :
    Goal I J G d N L R S := by
  have layout : Direct.Storage.Layout d N R L := ⟨pos,many,width,growth⟩
  obtain ⟨B,sub,bill,sol⟩ := Direct.Storage.prescribe G layout small
  refine ⟨B,sub,bill,?_⟩
  intro A hA num x b
  obtain ⟨y,stay,hit⟩ := sol A hA num x b
  refine ⟨y,?_,hit⟩
  intro i ok
  apply stay
  intro bad
  obtain ⟨mem,off⟩ := mem_sdiff.mp bad
  rcases ok with pin|mark|out
  · exact off (mem_union_left _ pin)
  · exact off (mem_union_right _ (mem_biUnion.mpr mark))
  obtain ⟨j,hj,r⟩ := mem_biUnion.mp mem
  exact out j hj r

theorem uniform (I J G : Type) [DecidableEq I] [DecidableEq J] [AddCommGroup G]
    [Fintype I] [Fintype G] (d N : ℕ) (L : Finset J) (R : J → Finset I)
    (pos : 0 < d) (many : 0 < N) (width : ∀ j ∈ L, (R j).card ≤ d)
    (growth : ∀ A ⊆ L, A.card ≤ N → 31*(d*A.card) ≤ 32*(A.biUnion R).card)
    (A : Finset J) (hA : A ⊆ L) (limit : A.card ≤ N) (b c : J → G) :
    (univ.filter fun x : I → G => ∀ j ∈ A, ∑ i ∈ R j, x i = b j).card =
    (univ.filter fun x : I → G => ∀ j ∈ A, ∑ i ∈ R j, x i = c j).card := by
  have law := Direct.Storage.equal_fibers (R := R) (N := N) (d := d) ⟨pos,many,width,growth⟩ hA limit b c
  have same (v : J → G) :
      (univ.filter fun x : I → G => ∀ j ∈ A, ∑ i ∈ R j, x i = v j) =
      univ.filter (Direct.Storage.agrees A R v) := by
    ext
    simp only [mem_filter,Direct.Storage.agrees]
  rw [same b,same c]
  exact law

theorem exposure (n : ℕ) (T : UniformBarrier.Tree (Fin n)) (A : Finset (Fin n))
    (a m : ℕ) (minimum : ∀ i ∈ A, m ≤
      (univ.filter fun x : Fin n → Bool => T.run (Function.update x i (! x i)) ≠ T.run x).card) :
    (A.card + 1 - 2^a)*m ≤ (height T - a)*2^n := by
  have goal : ∀ i ∈ A, m ≤ Direct.Storage.count T i := by
    intro i hi
    have same : (univ.filter fun x : Fin n → Bool =>
        T.run (Function.update x i (! x i)) ≠ T.run x) =
        (univ.filter fun x => Direct.Storage.changes T x i) := by
      ext
      simp only [mem_filter,Direct.Storage.changes]
    have e := minimum i hi
    rw [same] at e
    exact e
  simpa only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    Direct.Storage.ceiling_influence T A a m goal

#print axioms accepted
#print axioms uniform
#print axioms exposure
#print axioms Direct.Storage.Invariant.step
#print axioms Direct.Storage.close
#print axioms Direct.Storage.pivot
#print axioms Direct.Storage.fill
#print axioms Direct.Storage.prescribe
#print axioms Direct.Storage.equal_fibers
#print axioms Direct.Storage.ceiling_influence

end CheckPool
