import Direct.TensorImage
import Direct.Calibrate
import Mathlib.FieldTheory.Finite.GaloisField

/-! Recovery of erased codeword bits as well as message bits, and the
instantiation of the rank sampler on a tensor code of the required shape. -/
open Finset Direct.Coding Direct.Coding.Grid
open scoped BigOperators Classical
noncomputable section
namespace Direct.Tensor
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6000
variable {F : Type} [Field F] [Fintype F] {r b d m N a : ℕ}
  (node : Fin r ↪ F) (e : F ≃+ Word b)
  (idx : Fin m ↪ Cells r d × Fin b)
  (M : Fin (16*a) → Word b) (pos : 0 < a)
  (dist : ∀ v, v ≠ 0 → 2*a ≤ (univ.filter fun i => dot (M i) v ≠ 0).card)
  (fin : ((Fin d → F) × Fin (16*a)) ≃ Fin N)
  (room : 2*(d*r+1) ≤ Fintype.card F)

include pos dist in
theorem recover (Z : Finset (Fin N))
    (few : 128*Z.card ≤ Fintype.card (Fin d → F)*(16*a)) (j : Fin N) :
    Parity.Reads (code node e idx M fin room) (Fintype.card F*(16*a)) Z
      (fun x => code node e idx M fin room x j) := by
  let E := code node e idx M fin room
  obtain ⟨U,small,clean,rec⟩ :=
    symbol node e room (fin.symm j).1 (lost fin Z) (loss_bound fin Z few pos)
  let S := ((U ×ˢ (univ : Finset (Fin (16*a)))).map fin.toEmbedding) \ Z
  have size : S.card ≤ Fintype.card F*(16*a) := by
    apply (card_le_card sdiff_subset).trans
    rw [card_map,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ small
  have vanish : ∀ x, (∀ i ∈ S, E x i = 0) → E x j = 0 := by
    intro x zero
    have bit : encode node e (pad idx x) (fin.symm j).1 = 0 := by
      apply rec
      intro p hp
      apply read_symbol idx (Grid.outer node e room) M fin dist Z p (clean p hp)
      intro i hi
      exact zero _ (mem_sdiff.mpr ⟨mem_map.mpr ⟨(p,i),mem_product.mpr
        ⟨hp,mem_univ _⟩,rfl⟩,hi⟩)
    change dot (M (fin.symm j).2) (encode node e (pad idx x) (fin.symm j).1) = 0
    rw [bit]
    simp [dot]
  obtain ⟨R,sub,ok⟩ := support_of_kernel (fun x => E x)
    (fun x y i => congrFun (E.map_add x y) i) S (fun x => E x j)
    (fun x y => congrFun (E.map_add x y) j) vanish
  exact ⟨R,(card_le_card sub).trans size,fun _ h => (mem_sdiff.mp (sub h)).2,ok⟩

include pos dist in
theorem sound : Parity.Shape (code node e idx M fin room) (Fintype.card F*(16*a)) := by
  have size : N = Fintype.card (Fin d → F)*(16*a) := by
    have eq := Fintype.card_congr fin
    simpa only [Fintype.card_prod,Fintype.card_fin] using eq.symm
  refine ⟨?_,?_,closed node e idx M pos dist fin room⟩
  · intro Z small v
    exact concatenated_support idx (Grid.outer node e room) M fin dist pos Z
      (small.trans_eq size) v
  intro Z small j
  exact recover node e idx M pos dist fin room Z (small.trans_eq size) j

theorem build {v : ℕ} {s : Parameters} (scale : Scale m r s v b a) :
    ∃ E : Parity.Hom m s.N, Parity.Shape E s.l := by
  let K := GaloisField 2 b
  letI : Fintype K := Fintype.ofFinite K
  have hb := scale.field
  have order : Fintype.card K = 2^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b (by omega)
  have rank : Module.finrank Bit K = b := GaloisField.finrank 2 (by omega)
  let e : K ≃+ Word b := (Module.finBasisOfFinrankEq Bit K rank).equivFun.toAddEquiv
  let side := 2^(b-7)
  have exact_side : 128*side = Fintype.card K := by
    rw [order,show (128:ℕ) = 2^7 by decide]
    unfold side
    rw [← pow_add,Nat.add_sub_of_le hb]
  have sidepos : 0 < side := Nat.pow_pos (by decide)
  obtain ⟨node⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin side) ≤ Fintype.card K by rw [Fintype.card_fin]; omega)
  have room : 2*(32*side+1) ≤ Fintype.card K := by omega
  have order' : Fintype.card K = s.H := order.trans scale.order.symm
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Cells side 32 × Fin b) by
      simp only [Cells,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      rw [mul_comm]
      exact scale.capacity)
  let fin : ((Fin 32 → K) × Fin (16*a)) ≃ Fin s.N := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fun,
      Fintype.card_fin,order',mul_comm]
    exact scale.length.symm)
  obtain ⟨M,dist⟩ := inner_exists scale.rate
  have rate := scale.rate
  have proof := sound node e idx M (by omega) dist fin room
  have len : Fintype.card K*(16*a) ≤ s.l := by rw [order']; exact scale.support
  refine ⟨code node e idx M fin room,?_,?_,?_⟩
  · intro Z few i
    obtain ⟨R,sr,ok,valid⟩ := proof.message Z few i
    exact ⟨R,sr.trans len,ok,valid⟩
  · intro Z few i
    obtain ⟨R,sr,ok,valid⟩ := proof.coordinate Z few i
    exact ⟨R,sr.trans len,ok,valid⟩
  · exact fun z ok => proof.close z (fun S h => ok S (h.trans len))

end Direct.Tensor
