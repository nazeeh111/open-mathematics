import Dual
/-! Expose a product or a union of complete words inside a template.
This lets the separation proof keep all the earlier, fully checked
pieces, including witnesses using parity. -/
namespace Seven.Dual
open Seven.Template
set_option maxHeartbeats 1200000
variable {p : Palette} {m n d : Nat}

theorem by_parts {a b : Dual p m} (h : a.fixed = b.fixed) (e : a.forms = b.forms) :
    a = b := by
  cases a
  cases b
  simp only at h e
  cases h
  cases e
  rfl

theorem plain_times (s t : Book) :
    plain (times s t) = pairs (plain s) (plain t) := by
  induction s with
  | nil => simp [plain,times,pairs]
  | cons u s ih =>
    unfold plain times pairs at *
    rw [List.flatMap_cons,List.map_append,ih,List.map_cons,List.flatMap_cons]
    simp [Function.comp_def]

theorem expose_tile (a : Piece p m) (b : Piece p n) :
    exactPart (Seven.tile a b) = tile (exactPart a) (exactPart b) :=
  by_parts rfl (plain_times a.book b.book)

theorem expose_glue {a b : Piece p m} (h : Seven.Sep a b) :
    exactPart (Seven.glue a b h) = glue (exactPart a) (exactPart b) (exactSep h) :=
  by_parts rfl (List.map_append (l₁:=a.book) (l₂:=b.book) (f:= List.map some))

theorem expose_left {a b : Dual p m} {c : Dual p d} (h : a=b) (s : Sep b c) : Sep a c :=
  h.symm ▸ s

theorem expose_right {a b : Dual p m} {c : Dual p d} (h : a=b) (s : Sep c b) : Sep c a :=
  h.symm ▸ s
end Seven.Dual
