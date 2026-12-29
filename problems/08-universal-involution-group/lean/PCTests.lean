import PCCollect

/-!
The finite consistency questions in a triangular presentation.
For i ≤ j ≤ k and i < k the three shapes are the second action on k,
the square of the image of j, and the image of the rule between k and j.
The very same calculation also yields a necessary linear relation
on central discrepancies.
-/

namespace UniversalInvolutionGroup.PC

def shifted (err : Errors) (i : Nat) : Nat → Nat → Packet
  | 0, _ => none
  | fuel+1, x =>
    if low 268 x = 0 then some ([],0)
    else
      let j := first x
      match shifted err i fuel (x ^^^ 2^j) with
      | none => none
      | some (l,e) => some (wing i j :: l, err j i ^^^ e)

def compare (left right : Outcome) (extra : Nat) : Option Nat :=
  match left, right with
  | some (x,a), some (y,b) => if x = y then some (a ^^^ b ^^^ extra) else none
  | _, _ => none

def overlap (err : Errors) (i j k : Nat) : Option Nat :=
  if j = i then
    match shifted err i 269 (correction k i) with
    | none => none
    | some (l,e) => compare (run err (wing i k :: l)) (some (2^k,0)) e
  else if j = k then
    compare (run err [wing i j,wing i j]) (some (0,0)) 0
  else
    match shifted err i 269 (correction k j) with
    | none => none
    | some (l,e) => compare (run err [wing i k,wing i j])
        (run err (wing i j :: wing i k :: l)) (e ^^^ err k j)

theorem compare_some {left right : Outcome} {ext e : Nat} (h : compare left right ext = some e) :
    ∃ x a b, left = some (x,a) ∧ right = some (x,b) ∧ e = a ^^^ b ^^^ ext := by
  unfold compare at h
  split at h
  · rename_i x a y b
    split at h
    · rename_i he
      subst y
      cases h
      exact ⟨x,a,b,rfl,rfl,rfl⟩
    · cases h
  · cases h

theorem word_nil_of_low {x : Nat} (h : low 268 x = 0) : word 268 x = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i _ hi
  exact Nat.not_le_of_lt i.isLt (bit_above h hi)

variable {A : Type} {G : GroupLaws A} {g : Ix → A} {s m : Nat} {L : G.Linear} {err : Errors}
local infixr:70 " * " => G.mul

theorem shifted_sound (G : GroupLaws A) (g : Ix → A) {i : Ix} {fuel x e : Nat} {l : List Nat}
    (a : Above (i.val+1) x) (ok : shifted err i.val fuel x = some (l,e)) :
    Well (i.val+1) l ∧ repr G (twist table G g i) x = value G g l := by
  induction fuel generalizing x e l with
  | zero => simp [shifted] at ok
  | succ fuel ih =>
    rw [shifted] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨Well.nil,by rw [repr,word_nil_of_low h]; rfl⟩
    · rename_i h
      obtain ⟨lt,hf,hb⟩ := first_spec (Nat.le_refl _) h
      let j : Ix := ⟨first x,lt⟩
      have ij : i < j := a _ hb
      dsimp only at ok
      split at ok
      · cases ok
      · rename_i z u sub
        cases ok
        obtain ⟨c,k⟩ := ih (a.xor (Above.unit (a _ hb))) sub
        refine ⟨c.cons ((wing_above ij).of_le ij),?_⟩
        rw [repr_unpack G _ j hf,k,value_cons]
        exact congrArg (fun a => G.mul a (value G g z)) (repr_wing G g ij).symm

namespace Rules
variable (R : Rules G g s m L err)
include R

theorem shifted_conj {i : Ix} (hi : s ≤ i.val) {fuel x e : Nat} {l : List Nat}
    (a : Above (i.val+1) x) (ok : shifted err i.val fuel x = some (l,e)) :
    Adjust G m L (G.conj (repr G g x) (g i)) (value G g l) e := by
  induction fuel generalizing x e l with
  | zero => simp [shifted] at ok
  | succ fuel ih =>
    rw [shifted] at ok
    split at ok
    · rename_i h
      cases ok
      apply Adjust.of_eq
      rw [repr,word_nil_of_low h,value_nil]
      exact G.conj_one _
    · rename_i h
      obtain ⟨lt,hf,hb⟩ := first_spec (Nat.le_refl _) h
      let j : Ix := ⟨first x,lt⟩
      have ij : i < j := a _ hb
      dsimp only at ok
      split at ok
      · cases ok
      · rename_i z u sub
        cases ok
        rw [repr_unpack G g j hf,G.conj_mul,value_cons]
        exact (R.conjugate hi ij).mul (ih (a.xor (Above.unit (a _ hb))) sub)

end Rules
end UniversalInvolutionGroup.PC
