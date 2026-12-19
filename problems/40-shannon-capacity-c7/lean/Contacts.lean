import Physical
import Templates

/-!
Weighted contact counts of partial words. The third color is conservative.
It is always given to a free block. The odd-only part must separate from
the entire even product, including after arbitrary fillings.
-/
namespace C7.Contacts
open Seven Seven.Template Seven.Tint
set_option maxHeartbeats 3000000

def color (c : Paint) : Row → Tint
  | [] => e
  | none :: _ => star
  | some x :: s => join (c x) (color c s)

theorem color_append (c : Paint) (r s : Row) :
    color c (r ++ s) = join (color c r) (color c s) := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | none => cases color c s <;> rfl
    | some x => simp only [List.cons_append,color,ih,join_assoc]

theorem color_plain (c : Paint) (x : Word) : color c (x.map some) = shade c x := by
  induction x with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons,color,shade,ih]

theorem compatible {p : Palette} (hp : p.ok) {x : Row} {y : Word}
    (h : touch x (y.map some)) : Match (color p.side x) (shade p.base y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [touch,color,shade,Match]
  | cons a x ih =>
    cases y with
    | nil => exact False.elim h
    | cons b y =>
      cases a with
      | none => exact Or.inl rfl
      | some a => exact join_match (Palette.compatible hp a b h.1) (ih h.2)

/-- For a partial word with an odd-only label, even words are excluded. -/
theorem odd_separates {p : Palette} (hp : p.ok) {x : Row} {y : Word}
    (odd : color p.side x = o) (even : shade p.base y = e) : apart x (y.map some) := by
  intro h
  have z := compatible hp h
  rw [odd,even] at z
  simp [Match] at z

def scalar (n : Nat) (v : Profile) : Profile :=
  ⟨n*v.size,n*v.even,n*v.odd⟩

theorem mul_scalar (n m : Nat) (v w : Profile) :
    mul (scalar n v) (scalar m w) = scalar (n*m) (mul v w) := by
  simp only [mul,scalar,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm]

def unitWeight (c : Paint) (a b : Nat) (x : Row) : Profile :=
  scalar (price a b x) (atom (color c x))

def census (c : Paint) (a b : Nat) : Rows → Profile
  | [] => zero
  | x :: xs => plus (unitWeight c a b x) (census c a b xs)

theorem entry_mul (c : Paint) (a b : Nat) (x y : Row) :
    unitWeight c a b (x ++ y) = mul (unitWeight c a b x) (unitWeight c a b y) := by
  simp only [unitWeight,price_append,color_append,atom_join,mul_scalar]

theorem census_add (c : Paint) (a b : Nat) (x y : Rows) :
    census c a b (x ++ y) = plus (census c a b x) (census c a b y) := by
  induction x with
  | nil => simp [census,zero,plus]
  | cons p x ih => simp only [List.cons_append,census,ih,plus_assoc]

theorem census_pre (c : Paint) (a b : Nat) (x : Row) (s : Rows) :
    census c a b (s.map (x ++ ·)) = mul (unitWeight c a b x) (census c a b s) := by
  induction s with
  | nil => simp [census,zero,mul]
  | cons t s ih => simp only [List.map_cons,census,entry_mul,ih,mul_plus]

theorem census_product (c : Paint) (a b : Nat) (s t : Rows) :
    census c a b (pairs s t) = mul (census c a b s) (census c a b t) := by
  induction s with
  | nil => simp [pairs,census,zero,mul]
  | cons x s ih =>
    unfold pairs at *
    rw [List.flatMap_cons,census_add,census_pre,ih,census,plus_mul]

theorem census_plain (c : Paint) (a b : Nat) {s : Book} {d : Nat}
    (len : ∀ x ∈ s, x.length = d) :
    census c a b (plain s) = scalar (b^d) (Seven.score c s) := by
  induction s with
  | nil => simp [plain,census,Seven.score,scalar,zero]
  | cons x s ih =>
    have hx := len x (List.mem_cons_self ..)
    have tail := ih (fun y hy => len y (List.mem_cons_of_mem x hy))
    change plus (unitWeight c a b (x.map some)) (census c a b (plain s)) = _
    rw [tail,Seven.score,unitWeight,color_plain,price,plain_free,List.length_map,hx]
    simp [scalar,plus,Nat.mul_add]

theorem census_blank (c : Paint) (a b n : Nat) :
    census c a b (blanks (n+1)) = ⟨a^(n+1),0,0⟩ := by
  have col : color c (List.replicate (n+1) none) = star := by
    rw [List.replicate_succ]
    rfl
  simp [blanks,census,unitWeight,col,price,blanks_free,scalar,atom,plus,zero]

def right (c : Paint) (s : Rows) : Rows := s.filter (fun x => decide (color c x = o))
def left (c : Paint) (s : Rows) : Rows := s.filter (fun x => decide (color c x ≠ o))

theorem partition (c : Paint) (a b : Nat) (s : Rows) :
    Template.score a b (right c s) = (census c a b s).odd ∧
    Template.score a b (left c s) + Template.score a b (right c s) =
      (census c a b s).size := by
  induction s with
  | nil => simp [left,right,census,Template.score,zero]
  | cons x s ih =>
    unfold left right at *
    simp only [Template.score,List.filter_cons,census,plus,unitWeight,scalar] at *
    cases color c x <;> simp [atom] at * <;> omega

theorem safe {p : Palette} (hp : p.ok) (s : Rows) {t : Book}
    (pureEven : ∀ x ∈ t, shade p.base x = e) :
    separate (right p.side s) (plain t) := by
  intro x hx y hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  exact odd_separates hp (of_decide_eq_true (List.mem_filter.mp hx).2) (pureEven _ hw)

structure Certified (c : Paint) (a b d : Nat) (s : Rows) (v : Profile) : Prop where
  valid : good d s
  measured : census c a b s = v

variable {a b d h : Nat} {c : Paint} {s t : Rows} {v w : Profile}

theorem physical {p : Palette} {f : Factor} (ok : f.ok p = true) :
    Certified p.side a b 1 (plain f.words) (scalar b f.prof) := by
  have va := Factor.valid ok
  refine ⟨plain_good va,?_⟩
  rw [census_plain p.side a b va.1,Factor.score_ok ok,Nat.pow_one]

theorem hole (c : Paint) (a b n : Nat) :
    Certified c a b (n+1) (blanks (n+1)) ⟨a^(n+1),0,0⟩ :=
  ⟨blanks_good _,census_blank ..⟩

theorem product (x : Certified c a b d s v) (y : Certified c a b h t w) :
    Certified c a b (d+h) (pairs s t) (mul v w) :=
  ⟨pairs_good x.valid y.valid, by rw [census_product,x.measured,y.measured]⟩

theorem union (x : Certified c a b d s v) (y : Certified c a b d t w)
    (sep : separate s t) : Certified c a b d (s ++ t) (plus v w) := by
  refine ⟨⟨?_,List.pairwise_append.mpr ⟨x.valid.2,y.valid.2,sep⟩⟩,?_⟩
  · intro q hq
    exact (List.mem_append.mp hq).elim (x.valid.1 q) (y.valid.1 q)
  · rw [census_add,x.measured,y.measured]

/-- Package the weighted count for all evaluation points. -/
structure Block (p : Palette) (d : Nat) where
  rows : Rows
  table : Nat → Nat → Profile
  cert : ∀ a b, Certified p.side a b d rows (table a b)

namespace Block
variable {p : Palette} {i j : Nat}

def seed {f : Factor} (test : f.ok p = true) : Block p 1 :=
  ⟨plain f.words,fun _ b => scalar b f.prof,fun _ _ => physical test⟩

def freeBlock (p : Palette) (n : Nat) : Block p (n+1) :=
  ⟨blanks (n+1),fun a _ => ⟨a^(n+1),0,0⟩,fun _ _ => hole ..⟩

def cat (x : Block p i) (y : Block p j) : Block p (i+j) :=
  ⟨pairs x.rows y.rows,fun a b => mul (x.table a b) (y.table a b),
    fun a b => product (x.cert a b) (y.cert a b)⟩

def Gap (x y : Block p i) := separate x.rows y.rows

def cup (x y : Block p i) (g : Gap x y) : Block p i :=
  ⟨x.rows ++ y.rows,fun a b => plus (x.table a b) (y.table a b),
    fun a b => union (x.cert a b) (y.cert a b) g⟩

theorem Gap.symm {x y : Block p i} (g : Gap x y) : Gap y x := sep_sym g

theorem baseGap {f g : Factor} {hf : f.ok p = true} {hg : g.ok p = true}
    (h : f.sep g = true) : Gap (seed hf) (seed hg) :=
  plain_separate (Factor.cross hf hg h)

theorem leftGap {x u : Block p i} {y v : Block p j} (h : Gap x u) :
    Gap (cat x y) (cat u v) :=
  pairs_separate (x.cert 1 1).valid (u.cert 1 1).valid (Or.inl h)

theorem rightGap {x u : Block p i} {y v : Block p j} (h : Gap y v) :
    Gap (cat x y) (cat u v) :=
  pairs_separate (x.cert 1 1).valid (u.cert 1 1).valid (Or.inr h)

theorem across {x y z : Block p i} {g : Gap x y} (h : Gap x z) (t : Gap y z) :
    Gap (cup x y g) z := by
  intro a ha b hb
  rcases List.mem_append.mp ha with hx|hy
  · exact h a hx b hb
  · exact t a hy b hb

theorem into {x y z : Block p i} {g : Gap y z} (h : Gap x y) (t : Gap x z) :
    Gap x (cup y z g) :=
  (across h.symm t.symm).symm

theorem apply_table (x : Block p i) (hp : p.ok) (a b : Nat)
    (t : Book) (ht : ∀ y ∈ t, shade p.base y = e) :
    good i x.rows ∧ separate (right p.side x.rows) (plain t) ∧
    Template.score a b (right p.side x.rows) = (x.table a b).odd ∧
    Template.score a b (left p.side x.rows) + Template.score a b (right p.side x.rows)
      = (x.table a b).size := by
  refine ⟨(x.cert a b).valid,safe hp _ ht,?_⟩
  rw [← (x.cert a b).measured]
  exact partition ..

end Block

#print axioms C7.Contacts.Block.apply_table
#print axioms C7.Contacts.product
#print axioms C7.Contacts.union
#print axioms C7.Contacts.partition
#print axioms C7.Contacts.safe
#print axioms C7.Contacts.physical

end C7.Contacts
