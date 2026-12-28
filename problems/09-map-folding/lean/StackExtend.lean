import StackFront

namespace Morgan.Stack
open Sweep Arches

variable {X Y : List Event} {C D : List Gap} {P Q : Pages} {w v : Ranks}
  {a b : Wall} {p : Bool} {i j k : Nat} {f : Nat → Nat}

def Sound (X : List Event) (C : List Gap) :=
  ∃ w P, Done X w P ∧ View (born X) w P C

theorem Sound.start : Sound [] [blank] := by
  refine ⟨fun _ => ⟨0,0,true⟩,fun _ _ _ => False,?_,?_⟩
  · constructor
    · constructor
      · simp [born]
      · simp [born]
      · exact fun m => False.elim m
    · simp
    · simp
  · intro g m
    have := List.mem_singleton.mp m
    subst g
    constructor <;> simp [blank,gap,Hold,Walkway]

theorem Remap (a : Done X w P) (c : View (born X) w P C) (m : Strict f) :
    Done X (fun i => (w i).map f) (lift f P) ∧ View (born X) (fun i => (w i).map f) (lift f P) C :=
  ⟨a.map m,c.map m⟩

theorem born_append : born (X++Y) i ↔ born X i ∨ born Y i := by
  constructor
  · rintro ⟨e,h,t⟩
    rcases List.mem_append.mp h with m|m
    · exact .inl ⟨e,m,t⟩
    · exact .inr ⟨e,m,t⟩
  · rintro (⟨e,h,t⟩|⟨e,h,t⟩)
    · exact ⟨e,List.mem_append.mpr (.inl h),t⟩
    · exact ⟨e,List.mem_append.mpr (.inr h),t⟩

theorem born_single {e : Event} : born [e] i ↔ gave e i := by simp [born]

theorem retained (a : born X i) : born (X++Y) i := born_append.mpr (.inl a)

theorem appended (a : born Y i) : born (X++Y) i := born_append.mpr (.inr a)

theorem Done.extend (h : Done X w P) (old : Keeps (born X) w (born (X++Y)) v)
    (cl : Clean (born (X++Y)) v (union P Q))
    (placed : ∀ e ∈ Y, Placed v (union P Q) e)
    (present : ∀ e ∈ Y, ∀ i, touched e i → born (X++Y) i) :
    Done (X++Y) v (union P Q) := by
  refine ⟨cl,?_,?_⟩
  · intro e mem
    rcases List.mem_append.mp mem with x|t
    · have pre := h.placed x
      cases e with
      | turn op i j =>
        have u := (old i (h.haveWalls x (.inl rfl))).2
        have z := (old j (h.haveWalls x (.inr rfl))).2
        intro ne
        rw [u,z]
        obtain ⟨a,b,c,d⟩ := pre ne
        exact ⟨a,b,.inl c,.inl d⟩
      | change t i j =>
        have u := (old i (h.haveWalls x (.inl rfl))).2
        have z := (old j (h.haveWalls x (.inr rfl))).2
        change Flip _ (v i) (v j) _
        rw [u,z]
        obtain ⟨a,b,c,d⟩ := pre
        exact ⟨a,b,.inl c,.inl d⟩
    exact placed _ t
  · intro e i m hi
    rcases List.mem_append.mp m with n|n
    · exact retained (h.haveWalls n hi)
    exact present _ n _ hi

theorem Clean.more {U : Live} (h : Clean U w P) (old : ∀ i, U i → v i = w i)
    (new : ∀ i, born Y i → (v i).ok)
    (apart : ∀ i j, U i → born Y j → Distinct (w i) (v j))
    (separate : ∀ i j, born Y i → born Y j → i ≠ j → Distinct (v i) (v j))
    (hn : Plane (union P Q)) :
    Clean (fun i => U i ∨ born Y i) v (union P Q) := by
  refine ⟨?_,?_,hn⟩
  · intro i m
    rcases m with a|b
    · rw [old _ a]; exact h.ok a
    exact new _ b
  intro i j mi mj e
  rcases mi with a|a <;> rcases mj with b|b
  · rw [old _ a,old _ b]; exact h.distinct a b e
  · rw [old _ a]; exact apart i j a b
  · rw [old _ b]; exact (apart j i b a).symm
  exact separate _ _ a b e

def link (p : Bool) (a b : Wall) : Pages := fun q x y =>
  q = p ∧ (x = a.lo ∧ y = b.lo ∨ x = a.hi ∧ y = b.hi)

theorem plane_link (ab : a.lo ≤ b.lo) (ba : b.hi ≤ a.hi) (k : b.ok) :
    Plane (link p a b) := by
  unfold Wall.ok at k
  rintro _ _ _ _ _ ⟨_,h⟩ ⟨_,v⟩
  unfold Apart inside
  omega

theorem link_size (ab : a.lo ≤ b.lo) (ba : b.hi ≤ a.hi) (k : b.ok) :
    Within (link p a b) a.lo a.hi := by
  unfold Wall.ok at k
  rintro _ _ _ ⟨_,v⟩
  omega

def beyond (a b : Wall) (x : Nat) := x < a.lo ∨ a.hi < x ∨ b.lo < x ∧ x < b.hi

theorem link_far {x y : Nat} {q : Bool} (ab : a.lo ≤ b.lo) (ba : b.hi ≤ a.hi) (ok : b.ok)
    (u : beyond a b x) (v : beyond a b y) : Room (link p a b) q x y := by
  rintro _ _ ⟨_,h⟩
  unfold Wall.ok at ok
  unfold beyond at u v
  unfold Free Apart inside
  omega

end Morgan.Stack
