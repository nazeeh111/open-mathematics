import Direct.CompareEdge

/-! Counting pivotal edges by the leaf and the coordinates outside a dominating set. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

theorem const_dominators {t : DT I} {f : Labels I} (h : realizes t f)
    {i j : I} (dom : wins f i j) {x y : Input I} (ex : edge t j x)
    (ey : edge t j y) (lo : addr x t = addr y t) : x i = y i := by
  cases b : x i <;> cases c : y i
  · rfl
  · exact (fixed h dom ex b c lo).elim
  · exact (fixed h dom ey c b lo.symm).elim
  rfl

def pack (t : DT I) (W : Finset I) (x : Input I) : Fin t.leaves × (↥W → Bool) :=
  (⟨addr x t,addr_lt x t⟩,fun i => x i.val)

theorem edge_bound {t : DT I} {f : Labels I} (h : realizes t f) (j : I)
    (W : Finset I) (dom : ∀ i ∉ W, wins f i j) :
    (univ.filter (edge t j)).card ≤ t.leaves * 2^W.card := by
  let reg := (univ.filter (edge t j))
  let assign := fun x : ↥reg => pack t W x.val
  have good : Function.Injective assign := by
    intro x y same
    have eq : addr x.val t = addr y.val t :=
      congrArg Fin.val (congrArg Prod.fst same)
    have ax : edge t j x.val := (mem_filter.mp x.property).2
    have ay : edge t j y.val := (mem_filter.mp y.property).2
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ W
    · exact congrFun (congrArg Prod.snd same) ⟨i,hi⟩
    exact const_dominators h (dom _ hi) ax ay eq
  have count := Fintype.card_le_of_injective assign good
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,reg] using count

theorem edge_score {t : DT I} {f : Labels I} (h : realizes t f) (j : I)
    (S : Finset I) (dom : ∀ i ∈ S, wins f i j) (outside : j ∉ S) :
    (univ.filter (edge t j)).card * 2^(S.card+1) ≤ t.leaves * 2^(Fintype.card I) := by
  let V := insert j S
  let W := univ \ V
  have vw : W.card + (S.card+1) = Fintype.card I := by
    have a := card_sdiff_add_card_eq_card (show V ⊆ univ from subset_univ _)
    simpa [W,V,outside] using a
  have all : ∀ i ∉ W, wins f i j := by
    intro i u
    have q : i ∈ V := by simpa [W] using u
    rcases mem_insert.mp q with rfl|a
    · exact self_win _ _
    exact dom i a
  have b := Nat.mul_le_mul_right (2^(S.card+1)) (edge_bound h j W all)
  rwa [Nat.mul_assoc,← pow_add,vw] at b

end Direct.Compare
