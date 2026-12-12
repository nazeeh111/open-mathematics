import Certificates
namespace Seven
open Tint
set_option maxHeartbeats 1000000

/-- Finite languages with checked width, size, separation and an optional
    pure parity. The palette is shared by all factors in a construction. -/
structure Piece (p : Palette) (d : Nat) where
  book : Book
  weight : Nat
  label : Tint
  valid : Valid d book
  size : book.length = weight
  pure : Has p.base label book

variable {p : Palette} {d m n : Nat}

def Sep (a : Piece p m) (b : Piece p n) := Cross a.book b.book

theorem flip {a : Piece p m} {b : Piece p n} (h : Sep a b) : Sep b a := cross_sym h

def tile (a : Piece p m) (b : Piece p n) : Piece p (m+n) :=
  ⟨times a.book b.book, a.weight * b.weight, join a.label b.label,
   times_valid a.valid b.valid, by rw [times_len,a.size,b.size], times_has a.pure b.pure⟩

theorem first (a : Piece p m) (b : Piece p n) (c : Piece p m) (e : Piece p n)
    (h : Sep a c) : Sep (tile a b) (tile c e) :=
  times_cross a.valid c.valid (Or.inl h)

theorem second (a : Piece p m) (b : Piece p n) (c : Piece p m) (e : Piece p n)
    (h : Sep b e) : Sep (tile a b) (tile c e) :=
  times_cross a.valid c.valid (Or.inr h)

def common (a b : Tint) := if a=b then a else star

def glue (a b : Piece p d) (h : Sep a b) : Piece p d := by
  refine ⟨a.book++b.book,a.weight+b.weight,common a.label b.label,?_,?_,?_⟩
  · refine ⟨?_,List.pairwise_append.mpr ⟨a.valid.2,b.valid.2,h⟩⟩
    intro w hw
    exact (List.mem_append.mp hw).elim (a.valid.1 w) (b.valid.1 w)
  · rw [List.length_append,a.size,b.size]
  · unfold common
    split
    next eq =>
      by_cases wild : a.label=star
      · exact Or.inl wild
      right
      intro w hw
      rcases List.mem_append.mp hw with ha|hb
      · exact a.pure.resolve_left wild w ha
      · rw [eq] at wild ⊢
        exact b.pure.resolve_left wild w hb
    next => exact Or.inl rfl

theorem glueLeft {a b : Piece p d} {c : Piece p n} (h : Sep a b)
    (ha : Sep a c) (hb : Sep b c) : Sep (glue a b h) c := by
  intro u hu
  exact (List.mem_append.mp hu).elim (ha u) (hb u)

theorem glueRight {a b : Piece p d} {c : Piece p n} (h : Sep a b)
    (ha : Sep c a) (hb : Sep c b) : Sep c (glue a b h) :=
  flip (glueLeft h (flip ha) (flip hb))

def initial (p : Palette) (f : Factor) (h : f.ok p = true) (t : Tint)
    (ht : Has p.base t f.words) : Piece p 1 :=
  ⟨f.words,f.prof.size,t,Factor.valid h,
   (score_size p.side _).symm.trans (congrArg Profile.size (Factor.score_ok h)),ht⟩

theorem initial_cross {a b : Factor} {ha : a.ok p = true} {hb : b.ok p = true}
    {u v : Tint} {hu : Has p.base u a.words} {hv : Has p.base v b.words}
    (h : a.sep b = true) :
    Sep (initial p a ha u hu) (initial p b hb v hv) := Factor.cross ha hb h

structure Side (p : Palette) (d : Nat) where
  book : Book
  j : Nat
  q : Nat
  ok : SplitProof p d book j q

def outside (s : Side p d) : Piece p d :=
  ⟨out p.side s.book,s.q,star,filter_valid s.ok.valid _,s.ok.outside,Or.inl rfl⟩

def inside (s : Side p d) : Piece p d :=
  ⟨inn p.side s.book,s.j - s.q,star,filter_valid s.ok.valid _,s.ok.inner,Or.inl rfl⟩

theorem sides (s : Side p d) : Sep (outside s) (inside s) :=
  exclusive p.side s.ok.valid.2

theorem avoids (h : p.ok) (s : Side p d) (z : Piece p d) (hz : z.label = e) :
    Sep (outside s) z := by
  have t := z.pure
  rw [hz] at t
  exact excluded (Palette.compatible h) t

structure Inputs (p : Palette) where
  b2 : Side p 2
  b3 : Side p 3
  b4 : Side p 4
  b5 : Side p 5
  b6 : Side p 6
  b7 : Side p 7
  b8 : Side p 8
  b9 : Side p 9

theorem finish (a : Piece p 140) {M : Nat} (h : a.weight=M) :
    ∃ enc : Fin M → Fin 700 → Fin 7, ∀ i j, i ≠ j →
      ∃ k, 1 < dist (enc i k) (enc j k) :=
  encoder a.valid (a.size.trans h)

end Seven
