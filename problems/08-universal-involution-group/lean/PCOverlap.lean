import PCTests

/-!
Sufficiency of the triangular overlap checks for adjoining one new
involution. Only the presentation of the already constructed suffix
is used to justify a successful collection.
-/

namespace UniversalInvolutionGroup.PC

def Pass (err : Errors) (i j k : Ix) := ∃ p, overlap err i.val j.val k.val = some p

variable {A : Type} {G : GroupLaws A} {g : Ix → A} {i j k : Ix} {err : Errors}
local infixr:70 " * " => G.mul

theorem comm_of_exchange {x y z : A} (h : x*y = (y*x)*z) : G.comm x y = z := by
  rw [G.interchange] at h
  have e := congrArg (G.mul (G.inv (y*x))) h
  rw [← G.assoc (G.inv (y*x)) (y*x), G.invMul, G.oneMul,
    ← G.assoc (G.inv (y*x)) (y*x), G.invMul, G.oneMul] at e
  exact e

theorem eval_two (x y : Nat) : value G g [x,y] = repr G g x * repr G g y := by
  rw [value_cons,value_cons,value_nil,G.mulOne]

theorem Valid.finish (V : Valid table (i.val+1) G g) {l : List Nat} {x e : Nat}
    (w : Well (i.val+1) l) (ok : run err l = some (x,e)) :
    value G g l = repr G g x := ((V.toRules err).run_sound w ok).2.exact

theorem Valid.second (V : Valid table (i.val+1) G g) (ij : i < j)
    (passed : Pass err i i j) : twist table G (twist table G g i) i j = g j := by
  obtain ⟨p,ok⟩ := passed
  rw [overlap, if_pos rfl] at ok
  split at ok
  · cases ok
  · rename_i l e sh
    obtain ⟨x,a,b,one,two,_⟩ := compare_some ok
    cases two
    obtain ⟨w,t⟩ := shifted_sound G g ((above_corr ij).of_le (show i.val+1 ≤ j.val+1 from Nat.le_succ_of_le ij)) sh
    have he := V.finish (w.cons ((wing_above ij).of_le ij)) one
    rw [value_cons,repr_wing G g ij,repr_single] at he
    change (g j * repr G g (table.tail j i)) *
      repr G (twist table G g i) (table.tail j i) = g j
    rw [show repr G (twist table G g i) (table.tail j i) = value G g l from t]
    exact he

theorem Valid.image_square (V : Valid table (i.val+1) G g) (ij : i < j)
    (passed : Pass err i j j) : square G.mul (twist table G g i j) = G.one := by
  obtain ⟨p,ok⟩ := passed
  rw [overlap,if_neg (show j.val ≠ i.val from Nat.ne_of_gt ij),if_pos rfl] at ok
  obtain ⟨x,a,b,one,two,_⟩ := compare_some ok
  cases two
  have w := (wing_above ij).of_le ij
  have he := V.finish ((Well.nil.cons w).cons w) one
  rw [eval_two,repr_wing G g ij,repr_zero] at he
  exact he

theorem Valid.image_row (V : Valid table (i.val+1) G g) (ij : i < j) (jk : j < k)
    (passed : Pass err i j k) :
    G.comm (twist table G g i k) (twist table G g i j) =
      repr G (twist table G g i) (table.tail k j) := by
  obtain ⟨p,ok⟩ := passed
  rw [overlap,if_neg (show j.val ≠ i.val from Nat.ne_of_gt ij),if_neg (show j.val ≠ k.val from Nat.ne_of_lt jk)] at ok
  split at ok
  · cases ok
  · rename_i l e sh
    obtain ⟨x,a,b,one,two,_⟩ := compare_some ok
    have ik := Fin.lt_trans ij jk
    have wj := (wing_above ij).of_le ij
    have wk := (wing_above ik).of_le ik
    obtain ⟨w,t⟩ := shifted_sound G g ((above_corr jk).of_le (by omega : i.val+1 ≤ k.val+1)) sh
    have he := (V.finish ((Well.nil.cons wj).cons wk) one).trans
      (V.finish ((w.cons wk).cons wj) two).symm
    rw [eval_two, value_cons, value_cons, repr_wing G g ij, repr_wing G g ik,
      ← t, ← G.assoc (G.mul (g j) _)] at he
    exact comm_of_exchange he

end UniversalInvolutionGroup.PC
