import StackExtend

namespace Morgan.Stack
open Arches Sweep

variable {P : Pages} {a b c d m x y n : Nat} {f : Nat → Nat} {p : Bool}

structure Space (m : Nat) (f : Nat → Nat) : Prop where
  start : ∀ x, m < f x
  span : ∀ {x y}, x < y → f x + m < f y

theorem space (m : Nat) : ∃ f, Space m f := by
  refine ⟨fun x => (m+1)*(x+1),?_,?_⟩
  · intro x
    rw [Nat.mul_succ]
    omega
  · intro x y h
    have t := Nat.mul_le_mul_left (m+1) (show x+1+1 ≤ y+1 by omega)
    rw [Nat.mul_succ _ (x+1)] at t
    omega

theorem Space.strict (h : Space m f) : Strict f := by
  intro a b e
  have := h.span e
  omega

structure Near (f : Nat → Nat) (x u : Nat) : Prop where
  low : ∀ z, z < x → f z < u
  high : ∀ z, x < z → u < f z

theorem Space.near (h : Space m f) (l : f x ≤ a + m) (r : a ≤ f x + m) : Near f x a := by
  constructor
  · intro z hz; have := h.span hz; omega
  intro z hz; have := h.span hz; omega

theorem Strict.near (s : Strict f) (x : Nat) : Near f x (f x) :=
  ⟨fun _ h => s h,fun _ h => s h⟩

theorem Near.apart (t : Near f x a) (ne : x ≠ b) : a ≠ f b := by
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · exact Nat.ne_of_lt (t.high _ l)
  · exact (Nat.ne_of_lt (t.low _ l)).symm

theorem Near.miss (t : Near f x a) (e : a ≠ f x) (z : Nat) : a ≠ f z := by
  by_cases n : x = z
  · subst z; exact e
  exact t.apart n

theorem Near.zone (t : Near f x a) (d : Free b c x) :
    Free (f b) (f c) a ∧ (inside (f b) (f c) a ↔ inside b c x) := by
  obtain ⟨l,r⟩ := d
  refine ⟨⟨t.apart l,t.apart r⟩,?_⟩
  have := t.low b
  have := t.low c
  have := t.high b
  have := t.high c
  unfold inside
  omega

theorem Room.near (h : Room P p x y) (l : Near f x a) (r : Near f y b) :
    Room (lift f P) p a b := by
  rintro _ _ ⟨i,j,ij,rfl,rfl⟩
  obtain ⟨s,t,v⟩ := h ij
  have u := l.zone s
  have w := r.zone t
  exact ⟨u.1,w.1,u.2.trans (v.trans w.2.symm)⟩

theorem Room.window (l : Near f x a) (r : Near f x b)
    (u : f x < a ∧ f x < b ∨ a < f x ∧ b < f x) :
    Room (lift f P) p a b := by
  rintro _ _ ⟨i,j,_,rfl,rfl⟩
  have h (z) : (f z < a ↔ f z < b) ∧ (a < f z ↔ b < f z) := by
    by_cases k : z = x
    · subst z; omega
    rcases Nat.lt_or_gt_of_ne k with k'|k'
    · have := l.low _ k'; have := r.low _ k'; omega
    have := l.high _ k'; have := r.high _ k'; omega
  have := h i
  have := h j
  have aa := l.miss (by omega)
  have bb := r.miss (by omega)
  refine ⟨⟨aa _,aa _⟩,⟨bb _,bb _⟩,?_⟩
  unfold Apart inside
  omega

theorem Distinct.map {u v} (h : Distinct u v) (m : Strict f) :
    Distinct (u.map f) (v.map f) := by
  simpa only [Distinct,Wall.map,Wall.wrap,Wall.before,m.lt] using h

theorem scaled_free {v w : Wall}
    (n : Near f w.lo a) (t : Near f w.hi b) (dist : Distinct v w) :
    Distinct (v.map f) ⟨a,b,p⟩ := by
  rcases dist with e|e|e|e
  · exact .inl (n.low _ e)
  · exact .inr (.inl (t.high _ e))
  · exact .inr (.inr (.inl ⟨n.low _ e.1,t.high _ e.2⟩))
  · exact .inr (.inr (.inr ⟨n.high _ e.1,t.low _ e.2⟩))

theorem beside {w : Wall} (_ok : w.ok) (_m : Strict f) (_a0 : a < b)
    (n : Near f x a) (t : Near f x b)
    (side : f x < a ∨ b < f x) : Distinct (w.map f) ⟨a,b,p⟩ := by
  by_cases lt : x < w.lo
  · exact .inr (.inl (t.high _ lt))
  by_cases gt : w.hi < x
  · exact .inl (n.low _ gt)
  rcases side with l|r
  · by_cases eq : x = w.hi
    · subst x; exact .inl l
    have h : f w.lo < a := by
      by_cases e : x = w.lo
      · subst x; exact l
      exact n.low _ (by omega)
    exact .inr (.inr (.inl ⟨h,t.high _ (by omega)⟩))
  · by_cases eq : x = w.lo
    · subst x; exact .inr (.inl r)
    have h : b < f w.hi := by
      by_cases e : x = w.hi
      · subst x; exact r
      exact t.high _ (by omega)
    exact .inr (.inr (.inl ⟨n.low _ (by omega),h⟩))

end Morgan.Stack
