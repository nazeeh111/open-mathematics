import BooleanCaps

/-! Constant-size addresses for a word and its reversal. A slice
contains the positions lo through lo+len-1 of a common tape of letters.
The function 'read' specifies the contents and is not used by the parser. -/
namespace Morgan.Chart
abbrev Tape := Nat → Nat
abbrev Text := List Nat

structure Slice where
  lo : Nat
  len : Nat
  back : Bool
  deriving Inhabited, Repr

def segment (t : Tape) (a n : Nat) : Text := (List.range' a n).map t

theorem segment_cat (t : Tape) (a m n : Nat) :
    segment t a (m+n)=segment t a m ++ segment t (a+m) n := by
  simp only [segment,← List.range'_append_1,List.map_append]

theorem segment_one (t : Tape) (a : Nat) : segment t a 1 = [t a] := by
  simp [segment,List.range']

namespace Slice
def flip (s : Slice) := {s with back := !s.back}
def take (s : Slice) (k : Nat) : Slice :=
  ⟨if s.back then s.lo+s.len-k else s.lo,k,s.back⟩
def drop (s : Slice) (k : Nat) : Slice :=
  ⟨if s.back then s.lo else s.lo+k,s.len-k,s.back⟩
def letter (s : Slice) (t : Tape) (k : Nat) :=
  t (if s.back then s.lo+s.len-1-k else s.lo+k)
def read (s : Slice) (t : Tape) : Text :=
  let z := segment t s.lo s.len
  if s.back then z.reverse else z

variable {s : Slice} {t : Tape} {k n : Nat} {x y : Text} {b : Nat}

@[simp] theorem size (s : Slice) (t : Tape) : (s.read t).length=s.len := by
  unfold read;dsimp only;split <;> simp [segment]
@[simp] theorem len_take (s : Slice) (k : Nat) : (s.take k).len=k := rfl
@[simp] theorem len_drop (s : Slice) (k : Nat) : (s.drop k).len=s.len-k := rfl
@[simp] theorem len_flip (s : Slice) : s.flip.len=s.len := rfl

@[simp] theorem read_flip (s : Slice) (t : Tape) :
    s.flip.read t = (s.read t).reverse := by
  cases h : s.back <;> simp [flip,read,h]

theorem split (s : Slice) (t : Tape) (a : k≤s.len) :
    s.read t = (s.take k).read t ++ (s.drop k).read t := by
  have f := segment_cat t s.lo k (s.len-k)
  have g := segment_cat t s.lo (s.len-k) k
  rw [show k+(s.len-k)=s.len by omega] at f
  rw [Nat.sub_add_cancel a,show s.lo+(s.len-k)=s.lo+s.len-k by omega] at g
  cases h : s.back
  · simpa [read,take,drop,h] using f
  simp only [read,take,drop,h,if_true,g,List.reverse_append]

theorem one (s : Slice) (t : Tape) (a : s.len=1) :
    s.read t=[s.letter t 0] := by
  cases h : s.back <;> simp [read,letter,a,segment_one,h]

theorem pivot (s : Slice) (t : Tape) (a : k<s.len) :
    s.read t = (s.take k).read t ++ s.letter t k :: (s.drop (k+1)).read t := by
  have f := split (s.drop k) t (show 1≤(s.drop k).len by simp;omega)
  have g : (s.drop k).drop 1=s.drop (k+1) := by
    cases h : s.back <;> simp [drop,h,Nat.add_assoc,Nat.sub_sub]
  have h : ((s.drop k).take 1).read t=[s.letter t k] := by
    rw [one _ _ rfl]
    cases d : s.back <;> simp [letter,take,drop,d] <;> congr 1 <;> omega
  rw [split s t (Nat.le_of_lt a),f,g,h,List.singleton_append]

theorem decode (a : s.read t=x++y) :
    (s.take x.length).read t=x ∧ (s.drop x.length).read t=y := by
  have e := congrArg List.length a
  simp only [size,List.length_append] at e
  rw [split s t (show x.length ≤ s.len by omega)] at a
  exact List.append_inj a (by simp)

theorem middle (a : s.read t=x++b::y) :
    (s.take x.length).read t=x ∧ s.letter t x.length=b ∧
      (s.drop (x.length+1)).read t=y := by
  have e := congrArg List.length a
  simp only [size,List.length_append,List.length_cons] at e
  rw [pivot s t (show x.length < s.len by omega)] at a
  obtain ⟨u,v⟩ := List.append_inj a (by simp)
  exact ⟨u,List.cons.inj v⟩

theorem left (s : Slice) (t : Tape) (a : 0<s.len) :
    s.read t=s.letter t 0::(s.drop 1).read t := by
  have b := pivot s t a
  have c : (s.take 0).read t=[] := by apply List.eq_nil_of_length_eq_zero; simp
  rw [c,List.nil_append] at b
  exact b

theorem right (s : Slice) (t : Tape) (a : 0<s.len) :
    s.read t=(s.take (s.len-1)).read t++[s.letter t (s.len-1)] := by
  have b := pivot s t (show s.len-1<s.len by omega)
  have c : (s.drop (s.len-1+1)).read t=[] := by
    apply List.eq_nil_of_length_eq_zero
    simp;omega
  rw [c] at b
  exact b

theorem first (a : s.read t=b::x) :
    s.letter t 0=b ∧ (s.drop 1).read t=x := by
  have e := congrArg List.length a
  simp only [size,List.length_cons] at e
  rw [s.left t (by omega)] at a
  exact List.cons.inj a

theorem last (a : s.read t=x++[b]) :
    (s.take (s.len-1)).read t=x ∧ s.letter t (s.len-1)=b := by
  have e := congrArg List.length a
  simp only [size,List.length_append,List.length_cons,List.length_nil] at e
  rw [s.right t (by omega)] at a
  obtain ⟨u,v⟩ := List.append_inj a (by simp [e])
  exact ⟨u,(List.cons.inj v).1⟩

def Fits (L : Nat) (s : Slice) := s.lo+s.len ≤ L

theorem Fits.flip {L} (h : Fits L s) : Fits L s.flip := h

theorem Fits.take {L} (h : Fits L s) (a : k ≤ s.len) : Fits L (s.take k) := by
  unfold Fits at *
  simp only [Slice.take]
  split <;> omega

theorem Fits.drop {L} (h : Fits L s) (a : k ≤ s.len) : Fits L (s.drop k) := by
  unfold Fits at *
  simp only [Slice.drop]
  split <;> omega

end Slice
end Morgan.Chart
