import PCCross

/-!
Collecting an arbitrary list of mask factors, with central discrepancies
encoded by XOR. The semantics uses the actual group multiplication and
ordered word evaluation. There is no associativity assumption about
the candidate bit-mask multiplication.
-/

namespace UniversalInvolutionGroup.PC

def slide (err : Errors) (i x : Nat) : Packet :=
  if x = 0 then some ([],0) else action err i 61 x

def collectLoop (err : Errors) : Nat → Nat → List Nat → Outcome
  | 0, _, _ => none
  | _+1, x, [] => some (x,0)
  | fuel+1, x, y::l =>
    if x = 0 then collectLoop err fuel y l
    else if low 60 y = 0 then collectLoop err fuel (x ^^^ y) l
    else
      let i := first y
      let a := low (i+1) x
      match slide err i (x ^^^ a) with
      | none => none
      | some (t,e) =>
        match collectLoop err fuel (a ^^^ 2^i) (t ++ (y ^^^ 2^i) :: l) with
        | none => none
        | some (w,f) => some (w,e ^^^ f)

def run (err : Errors) (l : List Nat) : Outcome := collectLoop err 4096 0 l

variable {A : Type} {G : GroupLaws A} {g : Ix → A} {s m : Nat} {L : G.Linear} {err : Errors}
local infixr:70 " * " => G.mul

namespace Rules
variable (R : Rules G g s m L err)
include R

theorem slide_sound {i : Ix} (hi : s ≤ i.val) {x e : Nat} {l : List Nat}
    (a : Above (i.val+1) x) (ok : slide err i.val x = some (l,e)) :
    Well s l ∧ Adjust G m L (G.conj (repr G g x) (g i)) (value G g l) e := by
  rw [slide] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨Well.nil,Adjust.of_eq (by rw [h,repr_zero,G.conj_one,value_nil])⟩
  · exact R.action_sound hi a ok

theorem place {i : Ix} (hi : s ≤ i.val) {x y e : Nat} {t : List Nat}
    (bit : low (i.val+1) y = 2^i.val)
    (ok : slide err i.val (PC.high (i.val+1) x) = some (t,e)) (l : List Nat) :
    Well s t ∧ Adjust G m L (repr G g x * value G g (y::l))
      (repr G g (low (i.val+1) x ^^^ 2^i.val) * value G g (t ++ (y ^^^ 2^i.val) :: l)) e := by
  obtain ⟨h,c⟩ := R.slide_sound hi (high_above _ _) ok
  refine ⟨h,?_⟩
  rw [value_cons, repr_unpack G g i bit, repr_parts G g (i.val+1) x, value_append,
    repr_flip G g i (low_bound _ _) (R.sq i hi), value_cons]
  have q := c.right (repr G g (y ^^^ 2^i.val) * value G g l)
  have t₁ := (q.left (g i)).left (repr G g (low (i.val+1) x))
  have push (a b : A) : b * G.conj a b = a * b := by
    unfold GroupLaws.conj
    rw [← G.assoc, G.mulInv, G.oneMul]
  rw [← G.assoc (g i) (G.conj _ _), push] at t₁
  simp only [G.assoc] at t₁ ⊢
  exact t₁

theorem collect_sound {fuel x w e : Nat} {l : List Nat}
    (a : Above s x) (b : Well s l)
    (ok : collectLoop err fuel x l = some (w,e)) :
    Above s w ∧ Adjust G m L (repr G g x * value G g l) (repr G g w) e := by
  induction fuel generalizing x l w e with
  | zero => simp [collectLoop] at ok
  | succ fuel ih =>
    cases l with
    | nil =>
      rw [collectLoop] at ok
      cases ok
      exact ⟨a, Adjust.of_eq (G.mulOne _)⟩
    | cons y l =>
      rw [collectLoop] at ok
      split at ok
      · rename_i h
        rw [h,repr_zero,G.oneMul,value_cons]
        exact ih b.head b.tail ok
      split at ok
      · rename_i h
        have q : Above (max s 60) y :=
          fun k hk => Nat.max_le.mpr ⟨b.head _ hk, (Above.of_low_zero h) _ hk⟩
        rw [value_cons, ← G.assoc, ← R.add_high _ q]
        exact ih (a.xor b.head) b.tail ok
      rename_i h
      obtain ⟨lt,hf,hb⟩ := first_spec (by decide : 60 ≤ 268) h
      let i : Ix := ⟨first y,Nat.lt_trans lt (by decide)⟩
      have hi : s ≤ i.val := b.head _ hb
      dsimp only at ok
      split at ok
      · cases ok
      · rename_i t d act
        split at ok
        · cases ok
        · rename_i u f sub
          cases ok
          obtain ⟨c,k⟩ := R.place (i := i) (x := x) hi hf act l
          obtain ⟨sw,p⟩ := ih ((a.low_part _).xor (Above.unit hi))
            (c.append (b.tail.cons (b.head.xor (Above.unit hi)))) sub
          exact ⟨sw,k.trans p⟩

theorem run_sound {l : List Nat} {w e : Nat} (h : Well s l) (ok : run err l = some (w,e)) :
    Above s w ∧ Adjust G m L (value G g l) (repr G g w) e := by
  obtain ⟨a,p⟩ := R.collect_sound (Above.zero s) h ok
  rw [repr_zero,G.oneMul] at p
  exact ⟨a,p⟩

end Rules

end UniversalInvolutionGroup.PC
