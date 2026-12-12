import Words
namespace Seven
set_option maxHeartbeats 1000000

inductive Tint where
  | e | o | star
  deriving DecidableEq, BEq
open Tint

def join : Tint → Tint → Tint
  | e, x => x
  | o, e => o
  | o, o => e
  | _, _ => star

theorem join_assoc (x y z) : join (join x y) z = join x (join y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem join_comm (x y) : join x y = join y x := by
  cases x <;> cases y <;> rfl

abbrev Paint := Nat → Tint
def shade (c : Paint) : Word → Tint
  | [] => e
  | x :: xs => join (c x) (shade c xs)

theorem shade_single (c : Paint) (x) : shade c [x] = c x := by
  simp only [shade]
  cases c x <;> rfl

theorem shade_append (c : Paint) (u v) :
    shade c (u ++ v) = join (shade c u) (shade c v) := by
  induction u with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, shade, ih, join_assoc]

def Match (a b : Tint) : Prop := a=star ∨ b=star ∨ a=b
theorem join_match {a b p q} (h : Match a b) (g : Match p q) :
    Match (join a p) (join b q) := by
  have st (u) : join u star = star := by cases u <;> rfl
  have st' (u) : join star u = star := by cases u <;> rfl
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
    simp [Match,st,st']

theorem match_words {c b : Paint} (h : ∀ x y, Near x y → Match (c x) (b y))
    {u v} (huv : Close u v) : Match (shade c u) (shade b v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Close,shade,Match]
  | cons a u ih =>
    cases v with
    | nil => exact False.elim huv
    | cons s v => exact join_match (h _ _ huv.1) (ih huv.2)

structure Profile where
  size : Nat
  even : Nat
  odd : Nat
  deriving DecidableEq

def plus (a b : Profile) : Profile :=
  ⟨a.size+b.size,a.even+b.even,a.odd+b.odd⟩
def mul (a b : Profile) : Profile :=
  ⟨a.size*b.size,a.even*b.even+a.odd*b.odd,a.even*b.odd+a.odd*b.even⟩
def zero : Profile := ⟨0,0,0⟩
def atom : Tint → Profile
  | e => ⟨1,1,0⟩
  | o => ⟨1,0,1⟩
  | star => ⟨1,0,0⟩

theorem plus_assoc (a b c) : plus (plus a b) c = plus a (plus b c) := by
  simp [plus,Nat.add_assoc]

theorem mul_plus (a b c) : mul a (plus b c) = plus (mul a b) (mul a c) := by
  simp [mul,plus,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm]

theorem plus_mul (a b c) : mul (plus a b) c = plus (mul a c) (mul b c) := by
  simp [mul,plus,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm]

theorem atom_join (a b) : atom (join a b) = mul (atom a) (atom b) := by
  cases a <;> cases b <;> rfl

def score (c : Paint) : Book → Profile
  | [] => zero
  | w::ws => plus (atom (shade c w)) (score c ws)

theorem score_size (c : Paint) (s : Book) : (score c s).size = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [score,plus,List.length_cons,ih]
    cases shade c a <;> simp [atom,Nat.add_comm]

theorem score_app (c : Paint) (s t : Book) :
    score c (s ++ t) = plus (score c s) (score c t) := by
  induction s with
  | nil => simp [zero,score,plus]
  | cons a s ih => simp only [List.cons_append, score, ih, plus_assoc]

theorem score_cat (c : Paint) (x : Word) (s : Book) :
    score c (s.map (x ++ ·)) = mul (atom (shade c x)) (score c s) := by
  induction s with
  | nil => simp [score,mul,zero]
  | cons a s ih => simp only [List.map_cons,score,ih,shade_append,atom_join,mul_plus]

theorem score_times (c : Paint) (s t : Book) :
    score c (times s t) = mul (score c s) (score c t) := by
  induction s with
  | nil => simp [times,score,mul,zero]
  | cons a s ih =>
    unfold times at *
    rw [List.flatMap_cons,score_app,score_cat,ih,score,plus_mul]

def out (c : Paint) (s : Book) := s.filter (fun x => decide (shade c x = o))
def inn (c : Paint) (s : Book) := s.filter (fun x => decide (shade c x ≠ o))

theorem sizes (c : Paint) (s : Book) :
    (out c s).length = (score c s).odd ∧
    (inn c s).length + (out c s).length = s.length := by
  unfold out inn
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    simp only [List.filter_cons,score,plus,List.length_cons]
    cases shade c a <;> simp [atom,ih.1] at * <;> omega

theorem filter_valid {s : Book} {d} (h : Valid d s) (p : Word → Bool) :
    Valid d (s.filter p) :=
  ⟨fun u hu => h.1 u (List.mem_filter.mp hu).1,h.2.filter p⟩

theorem exclusive {s : Book} (c : Paint) (h : s.Pairwise Far) : Cross (out c s) (inn c s) := by
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := List.mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := List.mem_filter.mp hy
  have ne : x ≠ y := by
    intro e
    subst y
    exact of_decide_eq_true hy₂ (of_decide_eq_true hx₂)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx₁
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy₁
  have ij : i ≠ j := by rintro rfl; exact ne rfl
  rcases Nat.lt_or_gt_of_ne ij with t|t
  · exact List.pairwise_iff_getElem.mp h i j hi hj t
  · exact fun e => List.pairwise_iff_getElem.mp h j i hj hi t (close_sym e)

def Has (c : Paint) (a : Tint) (s : Book) :=
  a=star ∨ ∀ x∈s, shade c x=a

theorem times_has {c a b s t} (hs : Has c a s) (ht : Has c b t) :
    Has c (join a b) (times s t) := by
  rcases hs with rfl | hs
  · exact Or.inl (by cases b <;> rfl)
  rcases ht with rfl | ht
  · exact Or.inl (by cases a <;> rfl)
  right
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_times.mp hx
  rw [shade_append,hs _ hu,ht _ hv]

theorem excluded {c b : Paint} {s t : Book}
    (h : ∀ x y, Near x y → Match (c x) (b y)) (ht : Has b e t) :
    Cross (out c s) t := by
  intro x hx y hy ne
  have eq : shade c x = o := of_decide_eq_true (List.mem_filter.mp hx).2
  have eq' := (ht.resolve_left (by decide)) y hy
  have a := match_words h ne
  simp [Match,eq,eq'] at a

end Seven
