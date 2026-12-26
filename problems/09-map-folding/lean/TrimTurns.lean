import DiskWords

/-! One cancellation of consecutive opposite corners, in any context. -/
namespace Morgan.DiskWords
open Sweep

inductive Erase : Word → Word → Prop where
  | cr {x} : Erase (2::3::x) x
  | rc {x} : Erase (3::2::x) x
  | next {a x y} (h : Erase x y) : Erase (a::x) (a::y)

variable {w x y z : Word} {a b : Nat}

theorem Erase.not_nil (h : Erase [] w) : False := by cases h

theorem Erase.single (h : Erase [a] w) : False := by
  cases h with | next h => exact h.not_nil

theorem Erase.pad (h : Erase x y) (a b : Word) : Erase (a++x++b) (a++y++b) := by
  have u : Erase (x++b) (y++b) := by
    induction h with
    | cr => exact .cr
    | rc => exact .rc
    | next _ ih => exact .next ih
  rw [List.append_assoc,List.append_assoc]
  induction a with
  | nil => exact u
  | cons _ _ ih => exact .next ih

theorem Erase.rev (h : Erase x y) : Erase x.reverse y.reverse := by
  induction h with
  | @cr x => simpa using (Erase.rc (x:=[])).pad x.reverse []
  | @rc x => simpa using (Erase.cr (x:=[])).pad x.reverse []
  | @next a x y _ ih => simpa using ih.pad [] [a]

theorem Erase.cons (h : Erase (a::x) w) :
    (a=2 ∧ x=3::w) ∨ (a=3 ∧ x=2::w) ∨ ∃ u, Erase x u ∧ w=a::u := by
  cases h with
  | cr => exact .inl ⟨rfl,rfl⟩
  | rc => exact .inr (.inl ⟨rfl,rfl⟩)
  | next h => exact .inr (.inr ⟨_,h,rfl⟩)

theorem Erase.endAt (h : Erase (x++[a]) w) :
    (a=2 ∧ x=w++[3]) ∨ (a=3 ∧ x=w++[2]) ∨ ∃ u, Erase x u ∧ w=u++[a] := by
  have t := h.rev
  simp at t
  rcases t.cons with ⟨rfl,q⟩ | ⟨rfl,q⟩ | ⟨u,c,q⟩
  · exact .inl ⟨rfl,by simpa using congrArg List.reverse q⟩
  · exact .inr (.inl ⟨rfl,by simpa using congrArg List.reverse q⟩)
  exact .inr (.inr ⟨u.reverse,by simpa using c.rev,by simpa using congrArg List.reverse q⟩)

theorem Erase.mark (h : Erase (x++[a]) w) (m : a < 2) : ∃ u, Erase x u ∧ w=u++[a] := by
  rcases h.endAt with q|q|q <;> first | exact q | omega

theorem Erase.stop (h : Erase (x++[3]) w) : x=w++[2] ∨ ∃ u, Erase x u ∧ w=u++[3] := by
  rcases h.endAt with q|q|q
  · omega
  · exact .inl q.2
  · exact .inr q

theorem Erase.start (h : Erase (3::x) w) : x=2::w ∨ ∃ u, Erase x u ∧ w=3::u := by
  rcases h.cons with q|q|q
  · omega
  · exact .inl q.2
  · exact .inr q

theorem Erase.join (h : Erase (x++y) w) :
    (∃ u, Erase x u ∧ w=u++y) ∨ (∃ v, Erase y v ∧ w=x++v) ∨
    (∃ u v, x=u++[2] ∧ y=3::v ∧ w=u++v) ∨ (∃ u v, x=u++[3] ∧ y=2::v ∧ w=u++v) := by
  induction x generalizing w with
  | nil => exact .inr (.inl ⟨w,h,rfl⟩)
  | cons a x ih =>
    change Erase (a::(x++y)) w at h
    rcases h.cons with ⟨rfl,q⟩ | ⟨rfl,q⟩ | ⟨z,k,rfl⟩
    · cases x with
      | nil => exact .inr (.inr (.inl ⟨[],w,rfl,q,rfl⟩))
      | cons b x =>
        simp at q
        obtain ⟨rfl,rfl⟩ := q
        exact .inl ⟨x,.cr,rfl⟩
    · cases x with
      | nil => exact .inr (.inr (.inr ⟨[],w,rfl,q,rfl⟩))
      | cons b x =>
        simp at q
        obtain ⟨rfl,rfl⟩ := q
        exact .inl ⟨x,.rc,rfl⟩
    rcases ih k with ⟨u,t,rfl⟩|⟨v,t,rfl⟩|⟨u,v,rfl,rfl,rfl⟩|⟨u,v,rfl,rfl,rfl⟩
    · exact .inl ⟨_,.next t,rfl⟩
    · exact .inr (.inl ⟨_,t,rfl⟩)
    · exact .inr (.inr (.inl ⟨a::u,v,rfl,rfl,rfl⟩))
    · exact .inr (.inr (.inr ⟨a::u,v,rfl,rfl,rfl⟩))

end Morgan.DiskWords
