import ProgramEncoding

/-!
A set of variables may be forced true. For each such variable only
the two strip directions incident with local stamp 7 change. The lift
interchanges stamps 6 and 8 in the template for true.
-/
namespace ThreeRows.Switch
open Stamps Encoding

variable {t l : Nat} {s : Fin t → Bool} {i j : Fin t} {x y k : Nat}

def selected (s : Fin t → Bool) (k : Nat) : Bool :=
  if h : k/10 < t then s ⟨k/10,h⟩ else false

def direction (s : Fin t → Bool) (k : Nat) :=
  if selected s k ∧ (k%10 = 6 ∨ k%10 = 7) then false else east t k

def swap (s : Fin t → Bool) (k : Nat) : Nat :=
  if selected s k then
    if k%10 = 6 then k+2 else if k%10 = 8 then k-2 else k
  else k

theorem v_eq (hx : x < 10) (hy : y < 10) (h : V i x = V j y) :
    i = j ∧ x = y := by
  unfold V at h
  exact ⟨Fin.ext (by omega),by omega⟩

theorem vmod (i : Fin t) (h : k < 10) : V i k % 10 = k := by
  unfold V
  omega

theorem selected_v (s : Fin t → Bool) (i : Fin t) (h : k < 10) :
    selected s (V i k) = s i := by
  have q : V i k / 10 = i.val := by unfold V; omega
  simp [selected,q,i.isLt]

theorem witness (h : selected s x) :
    ∃ i, s i = true ∧ x = V i (x%10) := by
  unfold selected at h
  split at h
  · rename_i hi
    refine ⟨⟨x/10,hi⟩,h,?_⟩
    change x = 10*(x/10) + x%10
    omega
  · contradiction

theorem east_v (i : Fin t) (h : k < 9) : east t (V i k) = sign 2 k := by
  unfold east
  rw [if_pos (vbound i (by omega)), vmod i (by omega), if_neg (by omega)]

theorem toggled (s : Fin t → Bool) (i : Fin t) (h : k = 6 ∨ k = 7) :
    direction s (V i k) = !s i := by
  unfold direction
  rw [selected_v _ _ (by omega), vmod _ (by omega), east_v _ (by omega)]
  rcases h with rfl|rfl <;> cases s i <;> decide

theorem ordinary (s : Fin t → Bool) (x) (h : x%10 ≠ 6 ∧ x%10 ≠ 7 ∨ 10*t ≤ x) :
    direction s x = east t x := by
  unfold direction
  split
  · rename_i u
    obtain ⟨i,_,hi⟩ := witness u.1
    have b := u.2
    unfold V at hi
    omega
  · rfl

theorem stable (s : Fin t → Bool) (i : Fin t) (off : s i = false) (h : k < 10) :
    direction s (V i k) = east t (V i k) := by
  simp [direction,selected_v _ _ h,off]

theorem swapped (s : Fin t → Bool) (i : Fin t) (on : s i = true) (h : k < 10) :
    swap s (V i k) =
      if k = 6 then V i 8 else if k = 8 then V i 6 else V i k := by
  unfold swap
  rw [selected_v _ _ h,on,if_pos rfl,vmod i h]
  unfold V
  repeat' first | split | omega

theorem moved (s : Fin t → Bool) (x : Nat) :
    swap s x = x ∨ ∃ i, s i = true ∧
      ((x = V i 6 ∧ swap s x = V i 8) ∨ (x = V i 8 ∧ swap s x = V i 6)) := by
  by_cases h : selected s x = true
  · obtain ⟨i,on,e⟩ := witness h
    by_cases a : x%10 = 6
    · rw [a] at e
      exact .inr ⟨i,on,.inl ⟨e,by rw [e,swapped s i on (by decide),if_pos rfl]⟩⟩
    by_cases b : x%10 = 8
    · rw [b] at e
      exact .inr ⟨i,on,.inr ⟨e,by rw [e,swapped s i on (by decide)]; rfl⟩⟩
    exact .inl (by simp [swap,h,a,b])
  · exact .inl (by simp [swap,h])

theorem involution (s : Fin t → Bool) (x : Nat) : swap s (swap s x) = x := by
  rcases moved s x with h|⟨i,on,⟨a,b⟩|⟨a,b⟩⟩
  · rw [h,h]
  · rw [b,swapped s i on (by decide),a]
    rfl
  · rw [b,swapped s i on (by decide),a]
    rfl

theorem within (s : Fin t → Bool) (hx : x < total t l) : swap s x < total t l := by
  rcases moved s x with h|⟨i,_,⟨_,b⟩|⟨_,b⟩⟩
  · rwa [h]
  · rw [b]; unfold V total; omega
  · rw [b]; unfold V total; omega

theorem tile_v (f : Formula t l) (k : Nat) (i : Fin t) :
    tile f k (V i 6) = tile f k (V i 8) := by
  have left (a : Tag t l) : Left a (V i 6) ↔ Left a (V i 8) := by
    cases a with
    | occurrence u b => cases b <;> simp [Left,mark,V] <;> omega
    | clause j =>
      simp only [Left,V,C,z]
      constructor <;> rintro ⟨x,hx,_,e⟩ <;> omega
    | divider =>
      simp only [Left,V,C,z]
      constructor <;> rintro ⟨j,e⟩ <;> omega
    | var u => simp only [Left,V]; omega
  have right (a : Tag t l) : Right f a (V i 6) ↔ Right f a (V i 8) := by
    cases a with
    | var u =>
      simp only [Right,V]
      constructor
      · rintro ⟨x,_,hx,e⟩
        exact ⟨8,by decide,by decide,by omega⟩
      · rintro ⟨x,_,hx,e⟩
        exact ⟨6,by decide,by decide,by omega⟩
    | clause j => simp only [Right,V,C,z]; omega
    | divider =>
      simp only [Right,V]
      constructor <;> rintro ⟨u,e⟩ <;> omega
    | occurrence u b =>
      simp only [Right,V,C,z]
      constructor <;> rintro ⟨j,a,_,_,e⟩ <;> omega
  unfold tile
  simp only [left,right]

theorem same_tile (f : Formula t l) (s : Fin t → Bool) (k x : Nat) :
    tile f k (swap s x) = tile f k x := by
  rcases moved s x with h|⟨i,_,⟨a,b⟩|⟨a,b⟩⟩
  · rw [h]
  · rw [b,a,tile_v]
  · rw [b,a,tile_v]

end ThreeRows.Switch
