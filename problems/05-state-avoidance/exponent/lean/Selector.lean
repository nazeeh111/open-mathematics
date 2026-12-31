import Std

/-! A selector with a separate output state. Both prefix-code selection
and a cyclic counter are covered. The lower bound accepts arbitrary words. -/
namespace Guarded

variable {S A X B : Type} [DecidableEq S]
variable {step : S → A → S} {q : S} {c : Nat}

structure Selector (step : S → A → S) (q : S) (X B : Type) (c : Nat) where
  root : S → X
  move : X → B → X
  out : X → S
  decode : List B → List A
  price : ∀ s, c * (decode s).length ≤ s.length + 1
  decode_nil : decode [] = []
  correct : ∀ x (s : List B), out (s.foldl move (root x)) = (decode s).foldl step x
  codes : ∀ a, ∃ s, decode s = [a]
  positions : ∀ z, ∃ x, ∃ s : List B, s.foldl move (root x) = z

namespace Selector
variable (T : Selector step q X B c)

def send (y : S) : Option X := if y = q then none else some (T.root y)

def act : Option X → Option B → Option X
  | none, none => some (T.root q)
  | none, some _ => none
  | some z, some b => some (T.move z b)
  | some z, none => T.send (T.out z)

theorem bits (z : X) (s : List B) :
    (s.map some).foldl T.act (some z) = some (s.foldl T.move z) := by
  induction s generalizing z with
  | nil => rfl
  | cons _ s ih => exact ih _

theorem hold (s : List B) : (s.map some).foldl T.act none = none := by
  induction s with
  | nil => rfl
  | cons _ s ih => exact ih

omit [DecidableEq S] in
theorem base (x : S) : T.out (T.root x) = x := by
  simpa only [T.decode_nil,List.foldl_nil] using T.correct x []

theorem pair (x : S) (s : List B) :
    (s.map some ++ [none,none]).foldl T.act (some (T.root x)) =
      some (T.root ((T.decode s).foldl step x)) := by
  rw [List.foldl_append,T.bits]
  simp only [List.foldl_cons,List.foldl_nil,act,T.correct]
  by_cases e : (T.decode s).foldl step x = q
  · rw [e]; simp [send,act]
  · simp [send,e,act,T.base]

theorem double_hold (s : List B) :
    (s.map some ++ [none,none]).foldl T.act none = none := by
  rw [List.foldl_append,T.hold]
  simp [act,send,T.base]

theorem lift (w : List A) : ∃ u : List (Option B),
    (∀ x, u.foldl T.act (some (T.root x)) = some (T.root (w.foldl step x))) ∧
    u.foldl T.act none = none := by
  induction w with
  | nil => exact ⟨[],fun _ => rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨u,hu,hn⟩ := ih
    obtain ⟨s,hs⟩ := T.codes a
    refine ⟨(s.map some ++ [none,none]) ++ u,fun x => ?_,?_⟩
    · rw [List.foldl_append,T.pair,hs,hu]
      rfl
    · rw [List.foldl_append,T.double_hold,hn]

theorem connected (sc : ∀ x y, ∃ w : List A, w.foldl step x = y) :
    ∀ x y, ∃ v : List (Option B), v.foldl T.act x = y := by
  have move_root (x y : S) : ∃ v : List (Option B),
      v.foldl T.act (some (T.root x)) = some (T.root y) := by
    obtain ⟨w,rfl⟩ := sc x y
    obtain ⟨u,hu,_⟩ := T.lift w
    exact ⟨u,hu _⟩
  have to_guard (x : Option X) : ∃ v : List (Option B), v.foldl T.act x = none := by
    cases x with
    | none => exact ⟨[],rfl⟩
    | some z =>
      by_cases e : T.out z = q
      · exact ⟨[none],by simp [act,send,e]⟩
      obtain ⟨u,h⟩ := move_root (T.out z) q
      refine ⟨none::(u ++ [none]),?_⟩
      rw [List.foldl_cons,act,send,if_neg e,List.foldl_append,h]
      simp [act,send,T.base]
  intro x y
  obtain ⟨v,hv⟩ := to_guard x
  cases y with
  | none => exact ⟨v,hv⟩
  | some z =>
    obtain ⟨a,s,es⟩ := T.positions z
    obtain ⟨u,hu⟩ := move_root q a
    refine ⟨v ++ (none::(u ++ s.map some)),?_⟩
    rw [List.foldl_append,hv,List.foldl_cons,act,List.foldl_append,hu,T.bits,es]

theorem synchronizing (w : List A) (y : S) (ne : y ≠ q)
    (reset : ∀ x, w.foldl step x = y) :
    ∃ u : List (Option B), ∃ t, ∀ x, u.foldl T.act x = t := by
  obtain ⟨u,hu,hn⟩ := T.lift w
  have g (x : S) : u.foldl T.act (some (T.root x)) = some (T.root y) := by
    rw [hu,reset]
  have k : u.foldl T.act (T.act (some (T.root y)) none) = some (T.root y) := by
    rw [act,T.base,send,if_neg ne,g]
  refine ⟨none::(u ++ (none::u)),some (T.root y),fun x => ?_⟩
  rw [List.foldl_cons,List.foldl_append,List.foldl_cons]
  cases x with
  | none => rw [act,g]; exact k
  | some z =>
    rw [act,send]
    split
    · rw [hn,act,g]
    · rw [g]; exact k

/-- A prefix ending midway through a selection still carries its guard.
    Each start is represented at the corresponding decoder position. -/
def Live (v : List (Option B)) (w : List A) (s : List B) : Prop :=
  (∃ x, v.foldl T.act x = none) ∧
  (∀ x, ∃ y, v.foldl T.act y =
    some (s.foldl T.move (T.root (w.foldl step x))))

theorem lower (d : Nat)
    (original : ∀ w : List A, w.length < d → ∃ x, w.foldl step x = q)
    (v : List (Option B)) (short : v.length < c*d) :
    ∃ x, v.foldl T.act x = none := by
  have aux (suffix : List (Option B)) : ∀ (prew : List (Option B)) w s,
      T.Live prew w s → c*w.length+s.length+suffix.length < c*d →
      ∃ x, (prew ++ suffix).foldl T.act x = none := by
    induction suffix with
    | nil =>
      intro prew w s live _
      rw [List.append_nil]
      exact live.1
    | cons b tail ih =>
      intro prew w s live length
      rw [List.length_cons] at length
      rw [show prew ++ b::tail = (prew ++ [b]) ++ tail by simp]
      obtain ⟨⟨z,hz⟩,every⟩ := live
      cases b with
      | some a =>
        refine ih _ w (s++[a]) ⟨⟨z,?_⟩,fun x => ?_⟩ ?_
        · rw [List.foldl_append,hz]; rfl
        · obtain ⟨y,hy⟩ := every x
          exact ⟨y,by rw [List.foldl_append,hy,List.foldl_append]; rfl⟩
        · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      | none =>
        have cost : c*(w++T.decode s).length+(List.nil : List B).length+tail.length < c*d := by
          rw [List.length_append,Nat.mul_add]
          have := T.price s
          simp only [List.length_nil]
          omega
        have small : (w++T.decode s).length < d := by
          apply Nat.lt_of_not_ge
          intro no
          have := Nat.mul_le_mul_left c no
          omega
        obtain ⟨x,hx⟩ := original _ small
        refine ih _ (w++T.decode s) [] ⟨?_,fun a => ?_⟩ cost
        · obtain ⟨y,hy⟩ := every x
          refine ⟨y,?_⟩
          rw [List.foldl_append,hy,List.foldl_cons,List.foldl_nil,act,T.correct,
            ← List.foldl_append,hx,send,if_pos rfl]
        · rw [List.foldl_nil]
          by_cases eq : (w++T.decode s).foldl step a = q
          · exact ⟨z,by rw [List.foldl_append,hz,eq]; rfl⟩
          obtain ⟨y,hy⟩ := every a
          exact ⟨y,by rw [List.foldl_append,hy,List.foldl_cons,List.foldl_nil,act,
            T.correct,← List.foldl_append,send,if_neg eq]⟩
  simpa using aux v [] [] [] ⟨⟨none,rfl⟩,fun x => ⟨some (T.root x),rfl⟩⟩ (by simpa)

end Selector
end Guarded
