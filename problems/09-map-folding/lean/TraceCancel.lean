import Std

/-! Freely cancelling words of signed vectors. A zero entry may be
erased and nonzero entries may be paired with additive inverses.
All words are finite. -/
namespace Morgan.Trace

abbrev Letter := Nat → Int
abbrev Path := List Letter

def back (a : Letter) : Letter := fun i => -a i
def zero : Letter := fun _ => 0

@[simp] theorem back_back (a : Letter) : back (back a) = a := by
  funext i
  simp [back]

@[simp] theorem back_zero : back zero = zero := by
  funext i
  simp [back,zero]

inductive Closed : Path → Prop
  | nil : Closed []
  | still : Closed [zero]
  | pair {v} (a : Letter) : Closed v → Closed (a :: (v ++ [back a]))
  | append {u v} : Closed u → Closed v → Closed (u++v)

variable {a b : Letter} {l u v w : Path}

theorem Closed.first (h : Closed (a::v)) :
    (a=zero ∧ Closed v) ∨
    ∃ x y, v=x++back a::y ∧ Closed x ∧ Closed y := by
  generalize e : a::v = l at h
  induction h generalizing v with
  | nil => contradiction
  | still => cases e; exact .inl ⟨rfl,.nil⟩
  | @pair x b d =>
    cases e
    exact .inr ⟨x,[],rfl,d,.nil⟩
  | @append x y d f ih jh =>
    cases x with
    | nil => exact jh e
    | cons b x =>
      cases e
      rcases ih rfl with ⟨r,t⟩|⟨q,u,r,s,t⟩
      · exact .inl ⟨r,.append t f⟩
      exact .inr ⟨q,u++y,by simp [r],s,.append t f⟩

theorem Closed.turn (h : Closed (a::v)) : Closed (v++[a]) := by
  rcases h.first with ⟨rfl,t⟩|⟨x,y,rfl,l,r⟩
  · exact .append t .still
  simpa using l.append (.pair (back a) r)

theorem Closed.rotate (h : Closed (u++v)) : Closed (v++u) := by
  induction u generalizing v with
  | nil => simpa using h
  | cons a u ih =>
    have t := (show Closed (a::(u++v)) from h).turn
    rw [List.append_assoc] at t
    simpa using ih t

theorem Closed.remove_zero (h : Closed (zero::v)) : Closed v := by
  rcases h.first with ⟨_,t⟩|⟨x,y,rfl,l,r⟩
  · exact t
  rw [back_zero]
  exact l.append (.append .still r)

theorem Closed.erase (h : Closed (a::back a::v)) : Closed v := by
  rcases h.first with ⟨rfl,t⟩|⟨x,y,p,l,r⟩
  · rw [back_zero] at t
    exact t.remove_zero
  cases x with
  | nil =>
    cases p
    exact r
  | cons b x =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj p
    rcases l.first with ⟨m,h⟩|⟨q,s,rfl,f,g⟩
    · rw [m]
      exact h.append (.append .still r)
    rw [back_back]
    simpa using f.append ((Closed.pair a g).append r)

theorem Closed.prefix (a : Closed u) (h : Closed (u++v)) : Closed v := by
  induction a generalizing v with
  | nil => exact h
  | still => exact h.remove_zero
  | @pair u a b ih =>
    have t := (show Closed (a::(u++[back a])++v) from h)
    have w := (show Closed (a::((u++[back a])++v)) from t).turn
    rw [List.append_assoc,List.append_assoc] at w
    have z := (show Closed (back a::(v++[a])) from ih w).turn
    have p := (show Closed (v++[a,back a]) by simpa using z).rotate
    exact p.erase
  | append _ _ ih jh =>
    rw [List.append_assoc] at h
    exact jh (ih h)

theorem Closed.suffix (b : Closed v) (h : Closed (u++v)) : Closed u :=
  b.prefix h.rotate

def inverse (u : Path) := u.reverse.map back

@[simp] theorem inverse_nil : inverse []=[] := rfl
@[simp] theorem inverse_cons (a : Letter) (u : Path) :
    inverse (a::u)=inverse u++[back a] := by simp [inverse]
@[simp] theorem inverse_append (u v : Path) :
    inverse (u++v)=inverse v++inverse u := by simp [inverse]
@[simp] theorem inverse_inverse (u : Path) : inverse (inverse u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

theorem Closed.rev (h : Closed u) : Closed (inverse u) := by
  induction h with
  | nil => exact .nil
  | still => simp only [inverse_cons,inverse_nil,List.nil_append,back_zero];exact .still
  | pair a _ ih => simp only [inverse_cons,inverse_append,inverse_nil,back_back,List.nil_append,List.singleton_append,List.cons_append];simpa using Closed.pair a ih
  | append _ _ ih jh => rw [inverse_append]; exact jh.append ih

theorem round_trip (u : Path) : Closed (u++inverse u) := by
  induction u with
  | nil => exact .nil
  | cons a l ih => simpa using Closed.pair a ih

theorem Closed.between (h : Closed (u++v)) (t : Closed (inverse v++w)) :
    Closed (u++w) := by
  have e := h.rotate.append t.rotate
  have b : Closed ((inverse v ++ v) ++ (u ++ w)) := by
    apply Closed.rotate (u:=u++w) (v:=inverse v ++ v)
    have z : Closed (v++((u++w)++inverse v)) := by simpa using e
    simpa using z.rotate
  exact (show Closed (inverse v++v) by simpa using round_trip (inverse v)).prefix b

#print axioms Closed.prefix
#print axioms Closed.erase

end Morgan.Trace
