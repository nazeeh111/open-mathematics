import Answers

/-!
Necessary conditions on an assigned word, its first token and its last
token. A complete short image contributes one token. A live image has two
tokens whose marked cores may overlap. Each test uses only one of them.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

structure Guard (β : Type) where
  unit : Bool := false
  ends : Option (β × β) := none
  pairs : List (β × β) := []

def blankGuard : Guard β := {}

def pinned (a z : β) : Guard β := { ends := some (a,z) }

def Guard.Holds (g : Guard β) (w u : List β) : Prop :=
  (g.unit = true → u.length = 1) ∧
  (∀ a z, g.ends = some (a,z) → u.head? = some a ∧ u.getLast? = some z) ∧
  (∀ x y, (x,y) ∈ g.pairs → [x] ++ u ++ [y] <:+: w)

def Suitable (m : Letter → List β) (u : List β) : Prop :=
  ∃ t, Present m t ∧ erase t = u

theorem suitable_of_stage {m : Letter → List β} {u : List β} {n : Nat}
    (h : u <:+: apply m (iterate n)) : Suitable m u := by
  rw [← erase_encode] at h
  obtain ⟨t,hp,he⟩ := lift_infix h
  exact ⟨t, ⟨n,hp⟩, he⟩

/-- At every marked occurrence a specified endpoint piece is a prefix,
a suffix, or the whole word, according to its two Boolean flags. -/
def Shows (B : Board β) (m : Letter → List β) (image token : List β)
    (front back : Bool) (u : Piece) : Prop :=
  token ≠ [] ∧
  ∀ t, Present m t → erase t = image →
    ∃ l v r, t = l ++ v ++ r ∧ erase v = token ∧ Binds B u v ∧
      (front = true → l = []) ∧ (back = true → r = [])

def may (k : Nat) (u : Piece) : Bool := k < u.span || u.mask != 0

variable {m : Letter → List β} {B : Board β} {u : Piece} {t : Tape β} {k : Nat}
    {image token : List β} {front back : Bool}

theorem Binds.may (h : Binds B u t) (cap : Contains m k B) (visible : Present m t) :
    Marked.may k u = true := by
  by_cases big : k < u.span
  · simp [Marked.may, big]
  have sz : t.length ≤ k := by rw [← h.1]; omega
  obtain ⟨i,hi⟩ := cap _ visible sz
  have nz : u.mask ≠ 0 := by
    intro no
    have bit := h.2 _ hi
    simp [no] at bit
  simp [Marked.may, nz]

theorem Shows.of_fixed (B : Board β) (m : Letter → List β)
    (hn : image ≠ []) : Shows B m image image true true (B.text image) := by
  refine ⟨hn,fun t _ h => ⟨[],t,[],by simp,h,?_,fun _ => rfl,fun _ => rfl⟩⟩
  rw [← h]
  exact Binds.text B t

private theorem cut_erase {a b : List β} (h : erase t = a ++ b) :
    ∃ p q, t = p ++ q ∧ erase p = a ∧ erase q = b :=
  ⟨t.take a.length, t.drop a.length, (List.take_append_drop _ _).symm,
    by rw [erase_take, h, List.take_left], by rw [erase_drop, h, List.drop_left]⟩

private theorem marked_single {x : β} (h : erase t = [x]) :
    ∃ a, t = [a] ∧ a.value = x := by
  cases t with
  | nil => simp [erase] at h
  | cons a t =>
    simp [erase] at h
    exact ⟨a, by simp [h.2],h.1⟩

private theorem bracketed {x y : β} (h : Suitable m ([x] ++ image ++ [y])) :
    ∃ a b t, Present m ([a] ++ t ++ [b]) ∧
      a.value = x ∧ b.value = y ∧ erase t = image := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨p,q,rfl,hp,hq⟩ := cut_erase e
  obtain ⟨l,t,rfl,hl,ht⟩ := cut_erase hp
  obtain ⟨a,rfl,ea⟩ := marked_single hl
  obtain ⟨b,rfl,eb⟩ := marked_single hq
  exact ⟨a,b,t,hs,ea,eb,ht⟩

def context (B : Board β) (front back : Bool) (u : Piece) (x y : β) : Piece :=
  ((if front then B.digit x else B.blank).cat u).cat (if back then B.digit y else B.blank)

theorem Shows.context (h : Shows B m image token front back u) (cap : Contains m k B)
    {x y : β} (hc : Suitable m ([x] ++ image ++ [y])) :
    may k (Marked.context B front back u x y) = true := by
  obtain ⟨a,b,t,visible,rfl,rfl,ht⟩ := bracketed hc
  have seen : Present m t := visible.infix ⟨[a],[b],rfl⟩
  obtain ⟨l,v,r,rfl,_,bind,hl,hr⟩ := h.2 t seen ht
  have left : Binds B (if front then B.digit a.value else B.blank)
      (if front then [a] else []) := by
    cases front
    · exact Binds.blank B
    · exact Binds.digit B a
  have right : Binds B (if back then B.digit b.value else B.blank)
      (if back then [b] else []) := by
    cases back
    · exact Binds.blank B
    · exact Binds.digit B b
  apply ((left.cat bind).cat right).may cap
  apply visible.infix
  refine ⟨if front then [] else [a] ++ l, if back then [] else r ++ [b], ?_⟩
  cases front <;> cases back <;> simp [List.append_assoc] at hl hr ⊢ <;>
    simp [hl,hr]

variable [DecidableEq β]

def allowed (B : Board β) (k : Nat) (g : Guard β) (front back : Bool)
    (token : List β) (u : Piece) : Bool :=
  (!g.unit || token.length == 1) &&
  (match g.ends with
   | none => true
   | some (a,z) => (!front || token.head? == some a) && (!back || token.getLast? == some z)) &&
  may k u &&
  g.pairs.all (fun e => may k (context B front back u e.1 e.2))

theorem Shows.allowed (h : Shows B m image token front back u) (cap : Contains m k B)
    {g : Guard β} {n : Nat} (holds : g.Holds (apply m (iterate n)) image)
    (seen : Suitable m image) : Marked.allowed B k g front back token u = true := by
  obtain ⟨t,ht,e⟩ := seen
  obtain ⟨l,v,r,rfl,ev,b,hl,hr⟩ := h.2 t ht e
  have possible := b.may cap (ht.infix ⟨l,r,rfl⟩)
  rw [erase_append, erase_append, ev] at e
  simp only [Marked.allowed, Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,possible⟩,?_⟩
  · cases eq : g.unit with
    | false => simp
    | true =>
      have one := holds.1 eq
      rw [← e,List.length_append,List.length_append] at one
      have nz := List.length_pos_iff.mpr h.1
      simp [show token.length = 1 by omega]
  · cases eq : g.ends with
    | none => rfl
    | some pair =>
      obtain ⟨x,y⟩ := pair
      obtain ⟨head,tail⟩ := holds.2.1 _ _ eq
      rw [← e] at head tail
      apply Bool.and_eq_true_iff.mpr
      constructor
      · cases front with
        | false => rfl
        | true =>
          rw [hl rfl] at head
          cases he : token with
          | nil => exact (h.1 he).elim
          | cons a p => simp [he,erase] at head; simp [head]
      · cases back with
        | false => rfl
        | true =>
          rw [hr rfl] at tail
          obtain ⟨a,p,hp⟩ := List.exists_cons_of_ne_nil
            (show token.reverse ≠ [] by simpa using h.1)
          have he : token = p.reverse ++ [a] := by simpa using congrArg List.reverse hp
          rw [he] at tail ⊢
          simp [erase] at tail
          simp [tail]
  · apply List.all_eq_true.mpr
    rintro ⟨x,y⟩ mem
    exact h.context cap (suitable_of_stage (holds.2.2 x y mem))

#print axioms Shows.allowed

end FormulaAvoidability.B5.Marked
