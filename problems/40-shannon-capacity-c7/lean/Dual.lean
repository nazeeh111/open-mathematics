import Histogram
import Weights

/-! Carry a concrete code and a family of templates in parallel. Hybrid
pieces can be separated only if both conclusions hold. -/
namespace Seven
open Template
set_option maxHeartbeats 1500000

structure Dual (p : Palette) (d : Nat) where
  fixed : Piece p d
  forms : Rows
  ok : good d forms

namespace Dual

variable {p : Palette} {k d m n : Nat}

def Sep (a : Dual p m) (b : Dual p n) :=
  Seven.Sep a.fixed b.fixed ∧ separate a.forms b.forms

theorem flip {a : Dual p m} {b : Dual p n} (h : Sep a b) : Sep b a :=
  ⟨Seven.flip h.1, sep_sym h.2⟩

def exactPart (a : Piece p d) : Dual p d := ⟨a,plain a.book,plain_good a.valid⟩

theorem exactSep {a : Piece p m} {b : Piece p n} (h : Seven.Sep a b) :
    Sep (exactPart a) (exactPart b) := ⟨h,plain_separate h⟩

def hole (a : Piece p d) : Dual p d := ⟨a,blanks d,blanks_good d⟩

def tile (a : Dual p m) (b : Dual p n) : Dual p (m+n) :=
  ⟨Seven.tile a.fixed b.fixed,pairs a.forms b.forms,pairs_good a.ok b.ok⟩

theorem first (a : Dual p m) (b : Dual p n) (c : Dual p m) (e : Dual p n)
    (h : Sep a c) : Sep (tile a b) (tile c e) :=
  ⟨Seven.first _ _ _ _ h.1,pairs_separate a.ok c.ok (Or.inl h.2)⟩

theorem second (a : Dual p m) (b : Dual p n) (c : Dual p m) (e : Dual p n)
    (h : Sep b e) : Sep (tile a b) (tile c e) :=
  ⟨Seven.second _ _ _ _ h.1,pairs_separate a.ok c.ok (Or.inr h.2)⟩

def glue (a b : Dual p d) (h : Sep a b) : Dual p d := by
  refine ⟨Seven.glue a.fixed b.fixed h.1,a.forms++b.forms,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (a.ok.1 u) (b.ok.1 u)
  · exact List.pairwise_append.mpr ⟨a.ok.2,b.ok.2,h.2⟩

theorem glueLeft {a b : Dual p d} {c : Dual p n} (h : Sep a b)
    (ha : Sep a c) (hb : Sep b c) : Sep (glue a b h) c := by
  refine ⟨Seven.glueLeft h.1 ha.1 hb.1,?_⟩
  intro u hu
  exact (List.mem_append.mp hu).elim (ha.2 u) (hb.2 u)

theorem glueRight {a b : Dual p d} {c : Dual p n} (h : Sep a b)
    (ha : Sep c a) (hb : Sep c b) : Sep c (glue a b h) :=
  flip (glueLeft h (flip ha) (flip hb))

def Tally (k : Nat) (x : Dual p d) (M : Nat) (v : Histogram) : Prop :=
  Weighs x.fixed M ∧ describes k x.forms v

theorem concrete {a : Piece p d} {M : Nat} (h : Weighs a M) :
    Tally k (exactPart a) M [M] := ⟨h,describe_plain (a.size.trans h)⟩

theorem freePart (k t : Nat) {a : Piece p (k*t)} {M : Nat} (h : Weighs a M) :
    Tally k (hole a) M (List.replicate t 0 ++ [1]) := ⟨h,describe_blanks k t⟩

theorem times_size {x : Dual p m} {y : Dual p n} {a b : Nat} {s t : Histogram}
    (hx : Tally k x a s) (hy : Tally k y b t) :
    Tally k (tile x y) (a*b) (conv s t) :=
  ⟨product_weight hx.1 hy.1,describe_product hx.2 hy.2⟩

theorem join_size {x y : Dual p d} {a b : Nat} {s t : Histogram}
    (h : Sep x y) (hx : Tally k x a s) (hy : Tally k y b t) :
    Tally k (glue x y h) (a+b) (Template.plus s t) :=
  ⟨union_weight h.1 hx.1 hy.1,describe_join hx.2 hy.2⟩

end Dual
end Seven
