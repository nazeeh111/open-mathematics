import PCMask
import PCErrors
import PCSegment

/-!
Specification of the collecting equations on a suffix. The index of
each central error is arbitrary here. The upper calculation gives
it an injective numbering. Consistency uses the trivial linear map.
-/

namespace UniversalInvolutionGroup.PC

variable {A : Type}

abbrev Errors := Nat → Nat → Nat

structure Rules (G : GroupLaws A) (g : Ix → A) (s m : Nat) (L : G.Linear)
    (err : Errors) : Prop where
  sq : ∀ j : Ix, s ≤ j.val → square G.mul (g j) = G.one
  high : ∀ j i : Ix, max s 60 ≤ j.val → max s 60 ≤ i.val → G.Commutes (g j) (g i)
  heavy : ∀ j i : Ix, s ≤ i.val → i < j → 11 < table.weight i + table.weight j →
    G.Commutes (g j) (g i)
  row : ∀ j i : Ix, s ≤ i.val → i < j →
    Adjust G m L (G.comm (g j) (g i)) (repr G g (table.tail j i)) (err j.val i.val)

variable {G : GroupLaws A} {g : Ix → A} {s m : Nat} {L : G.Linear} {err : Errors}
local infixr:70 " * " => G.mul

def wing (i j : Nat) : Nat := 2^j ^^^ correction j i

theorem repr_wing (G : GroupLaws A) (g : Ix → A) {i j : Ix} (ij : i < j) :
    repr G g (wing i.val j.val) = G.mul (g j) (repr G g (table.tail j i)) :=
  repr_push G g j (above_corr ij)

theorem wing_above {i j : Ix} (ij : i < j) :
    Above j.val (wing i.val j.val) :=
  (Above.unit (Nat.le_refl _)).xor ((above_corr ij).of_le (by omega))

theorem Valid.toRules (v : Valid table s G g) (err : Errors) :
    Rules G g s 0 (trivialLinear G) err := by
  have high (j i : Ix) (hj : max s 60 ≤ j.val) (hi : max s 60 ≤ i.val)
      (lt : i < j) : G.Commutes (g j) (g i) := by
    have a := (table_cut j (by decide : 6 ≤ 20)).mp (by change 60 ≤ _; omega)
    have b := (table_cut i (by decide : 6 ≤ 20)).mp (by change 60 ≤ _; omega)
    apply G.comm_eq_one_iff.mp
    rw [v.row j i (by omega) lt,table_empty_nat lt (by omega),repr_zero]
  refine ⟨v.sq, ?_, ?_, ?_⟩
  · intro j i hj hi
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact high _ _ hj hi h
    · rw [Fin.ext h]; rfl
    · exact (high _ _ hi hj h).symm
  · intro j i hi ij hw
    apply G.comm_eq_one_iff.mp
    rw [v.row j i hi ij,table_empty_nat ij (by omega),repr_zero]
  · intro j i hi ij
    exact ⟨G.one,G.center_one,rfl,(v.row _ _ hi ij).trans (G.mulOne _).symm⟩

namespace Rules

variable (R : Rules G g s m L err)
include R

theorem conjugate {j i : Ix} (hi : s ≤ i.val) (lt : i < j) :
    Adjust G m L (G.conj (g j) (g i)) (repr G g (wing i.val j.val)) (err j.val i.val) := by
  have h := (R.row j i hi lt).left (g j)
  rw [GroupLaws.comm, ← G.assoc, G.mulInv, G.oneMul, ← repr_wing G g lt] at h
  exact h

theorem add_high (x : Nat) {y : Nat} (hy : Above (max s 60) y) :
    repr G g (x ^^^ y) = repr G g x * repr G g y := by
  let val := fun (l : List Ix) (w : Nat) => eval G g (l.filter (fun i => w.testBit i.val))
  have insert (l : List Ix) (i : Ix) (w : Nat) :
      val (i::l) w = (if w.testBit i.val then g i else G.one) * val l w := by
    unfold val
    rw [List.filter_cons]
    cases w.testBit i.val <;> simp [eval,G.oneMul]
  have order : (List.finRange 268).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h
    simp only [List.getElem_finRange]
    exact h
  have aux (l : List Ix) (sorted : l.Pairwise (· < ·)) :
      val l (x ^^^ y) = val l x * val l y := by
    induction l with
    | nil => exact (G.oneMul _).symm
    | cons i l ih =>
      obtain ⟨ht,hs⟩ := List.pairwise_cons.mp sorted
      rw [insert, insert, insert, Nat.testBit_xor, ih hs]
      cases ey : y.testBit i.val
      · simp only [Bool.xor_false,Bool.false_eq_true,↓reduceIte,G.oneMul,G.assoc]
      · have hi := hy i.val ey
        have hc : g i * val l x = val l x * g i := by
          apply eval_commutes
          intro j hj
          have lt : i < j := ht j (List.mem_filter.mp hj).1
          exact R.high i j hi (Nat.le_trans hi (Nat.le_of_lt lt))
        have hsq : g i * g i = G.one := R.sq i (by omega)
        cases ex : x.testBit i.val
        · simp only [Bool.false_xor,Bool.false_eq_true,↓reduceIte,G.oneMul]
          rw [← G.assoc,hc,G.assoc]
        · simp only [Bool.true_xor,Bool.not_true,Bool.false_eq_true,↓reduceIte,G.oneMul]
          rw [hc,G.assoc,← G.assoc (g i),hsq,G.oneMul]
  exact aux _ order

end Rules
end UniversalInvolutionGroup.PC
