import Pieces
namespace Seven

/-- Do not normalize a large language to discover a tag. Carry the
    homogeneity certificate through the operations explicitly. -/
def Mark {p d} (a : Piece p d) (t : Tint) := Has p.base t a.book

variable {p : Palette} {m n : Nat} {x y : Tint}

theorem initial_mark (a : Piece p m) (h : a.label=x) : Mark a x :=
  h ▸ a.pure

theorem mul_mark {a : Piece p m} {b : Piece p n}
    (hx : Mark a x) (hy : Mark b y) : Mark (tile a b) (join x y) := times_has hx hy

theorem glue_mark {a b : Piece p m} (h : Sep a b)
    (hx : Mark a x) (hy : Mark b x) : Mark (glue a b h) x := by
  by_cases wild : x=Tint.star
  · exact Or.inl wild
  right
  intro w hw
  rcases List.mem_append.mp hw with l|r
  · exact (Or.resolve_left hx wild) w l
  · exact (Or.resolve_left hy wild) w r

theorem marked_avoid (h : p.ok) (s : Side p m) {z : Piece p m}
    (hz : Mark z Tint.e) : Sep (outside s) z :=
  excluded (Palette.compatible h) hz

end Seven
