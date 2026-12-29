import PCFirst
import PCRules

/-!
Move one generator left across an ordered suffix. The high part is
collected in one elementary abelian group. The lower letters become
ordered factors for the next pass. Exhausting a recursion bound is a
failed check, and never an accepted equality.
-/

namespace UniversalInvolutionGroup.PC

abbrev Outcome := Option (Nat × Nat)
abbrev Packet := Option (List Nat × Nat)

def reach (i : Nat) := start (12 - weight i)

set_option maxRecDepth 20000 in
theorem reach_le (i : Ix) : reach i.val ≤ 268 :=
  (by decide +kernel : ∀ j : Ix, reach j.val ≤ 268) i

def highAction (err : Errors) (i : Nat) : Nat → Nat → Outcome
  | 0, _ => none
  | fuel+1, x =>
    if low (reach i) x = 0 then some (x,0)
    else
      let j := first x
      match highAction err i fuel (x ^^^ 2^j) with
      | some (y,e) => some (wing i j ^^^ y, err j i ^^^ e)
      | none => none

def action (err : Errors) (i : Nat) : Nat → Nat → Packet
  | 0, _ => none
  | fuel+1, x =>
    if low 60 x = 0 then
      match highAction err i 269 x with
      | some (y,e) => some ([y],e)
      | none => none
    else
      let j := first x
      match action err i fuel (x ^^^ 2^j) with
      | some (l,e) => some (wing i j :: l, err j i ^^^ e)
      | none => none

variable {A : Type} {G : GroupLaws A} {g : Ix → A} {s m : Nat} {L : G.Linear} {err : Errors}
local infixr:70 " * " => G.mul

def value (G : GroupLaws A) (g : Ix → A) (l : List Nat) :=
  l.foldr (fun x a => G.mul (repr G g x) a) G.one

def Well (s : Nat) (l : List Nat) := ∀ x ∈ l, Above s x

theorem value_cons (x : Nat) (l : List Nat) :
    value G g (x::l) = repr G g x * value G g l := rfl

theorem value_nil : value G g [] = G.one := rfl

theorem value_append (l r : List Nat) : value G g (l++r) = value G g l * value G g r := by
  induction l with
  | nil => exact (G.oneMul _).symm
  | cons x l ih =>
    rw [List.cons_append, value_cons, value_cons, ih, G.assoc]

theorem Well.cons {l x} (h : Well s l) (hx : Above s x) : Well s (x::l) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|he
  · exact hx
  · exact h _ he

theorem Well.append {l r} (h : Well s l) (k : Well s r) : Well s (l++r) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (k x)

theorem Well.nil : Well s [] := by intro x h; cases h

theorem Well.head {x l} (h : Well s (x::l)) : Above s x := h x List.mem_cons_self

theorem Well.tail {x l} (h : Well s (x::l)) : Well s l :=
  fun _ he => h _ (List.mem_cons_of_mem _ he)

namespace Rules

variable (R : Rules G g s m L err)
include R

theorem past {i : Ix} (hi : s ≤ i.val) {x : Nat} (a : Above (i.val+1) x)
    (h : low (reach i.val) x = 0) : G.conj (repr G g x) (g i) = repr G g x := by
  have hc : G.Commutes (g i) (repr G g x) := by
    apply eval_commutes
    intro j hj
    have b := (List.mem_filter.mp hj).2
    have hj' := (Above.of_low_zero h) j.val b
    have cut := (table_cut j (by omega : 12 - table.weight i ≤ 20)).mp hj'
    exact (R.heavy j i hi (a _ b) (by omega)).symm
  unfold GroupLaws.conj
  rw [← hc,← G.assoc,G.invMul,G.oneMul]

theorem highAction_sound {i : Ix} (hi : s ≤ i.val) {fuel x y e : Nat}
    (a : Above (i.val+1) x) (b : Above (max s 60) x)
    (ok : highAction err i.val fuel x = some (y,e)) :
    Above (max s 60) y ∧
      Adjust G m L (G.conj (repr G g x) (g i)) (repr G g y) e := by
  induction fuel generalizing x y e with
  | zero => simp [highAction] at ok
  | succ fuel ih =>
    rw [highAction] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨b,Adjust.of_eq (R.past hi a h)⟩
    · rename_i h
      obtain ⟨lt,hf,hb⟩ := first_spec (reach_le i) h
      let j : Ix := ⟨first x, Nat.lt_of_lt_of_le lt (reach_le i)⟩
      have ij : i < j := a _ hb
      have hj : max s 60 ≤ j.val := b _ hb
      have aa := a.xor (Above.unit (a _ hb))
      have bb := b.xor (Above.unit hj)
      dsimp only at ok
      split at ok
      · rename_i z u sub
        cases ok
        obtain ⟨c,k⟩ := ih aa bb sub
        refine ⟨((wing_above ij).of_le hj).xor c, ?_⟩
        rw [repr_unpack G g j hf, G.conj_mul, R.add_high _ c]
        exact (R.conjugate hi ij).mul k
      · cases ok

theorem action_sound {i : Ix} (hi : s ≤ i.val) {fuel x e : Nat} {l : List Nat}
    (a : Above (i.val+1) x) (ok : action err i.val fuel x = some (l,e)) :
    Well s l ∧ Adjust G m L (G.conj (repr G g x) (g i)) (value G g l) e := by
  induction fuel generalizing x l e with
  | zero => simp [action] at ok
  | succ fuel ih =>
    rw [action] at ok
    split at ok
    · rename_i h
      split at ok
      · rename_i z u sub
        cases ok
        have b : Above (max s 60) x := by
          intro k hk
          exact Nat.max_le.mpr ⟨Nat.le_trans hi (Nat.le_of_succ_le (a k hk)),
            (Above.of_low_zero h) k hk⟩
        obtain ⟨c,k⟩ := R.highAction_sound hi a b sub
        refine ⟨Well.nil.cons (c.of_le (by omega)), ?_⟩
        rwa [value_cons,value_nil,G.mulOne]
      · cases ok
    · rename_i h
      obtain ⟨lt,hf,hb⟩ := first_spec (by decide : 60 ≤ 268) h
      let j : Ix := ⟨first x, Nat.lt_trans lt (by decide)⟩
      have ij : i < j := a _ hb
      have aa := a.xor (Above.unit (a _ hb))
      dsimp only at ok
      split at ok
      · rename_i z u sub
        cases ok
        obtain ⟨c,k⟩ := ih aa sub
        refine ⟨c.cons ((wing_above ij).of_le (Nat.le_trans hi (Nat.le_of_lt ij))), ?_⟩
        rw [repr_unpack G g j hf, G.conj_mul, value_cons]
        exact (R.conjugate hi ij).mul k
      · cases ok

end Rules

end UniversalInvolutionGroup.PC
