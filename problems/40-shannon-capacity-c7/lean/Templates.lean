import Words

/-! A template is a word of five-coordinate blocks with holes.
Two distinct templates must separate at a position fixed in both. -/
namespace Seven.Template
set_option maxHeartbeats 1800000

abbrev Row := List (Option Nat)
abbrev Rows := List Row

def meets : Option Nat → Option Nat → Prop
  | some u, some v => Near u v
  | _, _ => True

def touch : Row → Row → Prop
  | [], [] => True
  | x :: u, y :: v => meets x y ∧ touch u v
  | _, _ => False

def apart (u v : Row) := ¬ touch u v
def separate (s t : Rows) := ∀ u ∈ s, ∀ v ∈ t, apart u v
def good (n : Nat) (s : Rows) := (∀ u ∈ s, u.length = n) ∧ s.Pairwise apart

def free : Row → Nat
  | [] => 0
  | none :: u => free u + 1
  | some _ :: u => free u

theorem free_le (u : Row) : free u ≤ u.length := by
  induction u with
  | nil => simp [free]
  | cons a u ih => cases a <;> simp only [free,List.length_cons] <;> omega

theorem free_append (u v : Row) : free (u ++ v) = free u + free v := by
  induction u with
  | nil => simp [free]
  | cons a u ih => cases a <;> simp only [List.cons_append,free,ih] <;> omega

def price (a b : Nat) (u : Row) := a ^ free u * b ^ (u.length - free u)
def score (a b : Nat) (s : Rows) := (s.map (price a b)).sum

theorem price_append (a b : Nat) (u v : Row) :
    price a b (u ++ v) = price a b u * price a b v := by
  have fu := free_le u
  have fv := free_le v
  have sub : u.length + v.length - (free u + free v) =
      (u.length - free u) + (v.length - free v) := by omega
  simp only [price,free_append,List.length_append,sub,Nat.pow_add]
  ac_rfl

theorem score_join (a b : Nat) (s t : Rows) :
    score a b (s ++ t) = score a b s + score a b t := by
  simp only [score,List.map_append,List.sum_append]

theorem touch_sym {u v} (h : touch u v) : touch v u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [touch]
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h
    | cons b v =>
      refine ⟨?_,ih h.2⟩
      have p := h.1
      cases a <;> cases b <;> first | exact True.intro | exact near_sym p

theorem sep_sym {s t} (h : separate s t) : separate t s :=
  fun _ hu _ hv e => h _ hv _ hu (touch_sym e)

theorem touch_append {u v r s : Row} (h : u.length = v.length) :
    touch (u ++ r) (v ++ s) ↔ touch u v ∧ touch r s := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [touch]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have e : u.length = v.length := by simpa using h
      simp only [List.cons_append,touch,ih e,and_assoc]

def plain (s : Book) : Rows := s.map (List.map some)
def blanks (d : Nat) : Rows := [List.replicate d none]

theorem touch_plain {x y : Word} :
    touch (x.map some) (y.map some) ↔ Close x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [touch,Close]
  | cons a x ih => cases y <;> simp [touch,meets,Close,ih]

theorem plain_good {s d} (hs : Valid d s) : good d (plain s) := by
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    simpa using hs.1 w hw
  · apply List.pairwise_map.mpr
    exact hs.2.imp (fun h e => h (touch_plain.mp e))

theorem plain_separate {s t} (hs : Cross s t) : separate (plain s) (plain t) := by
  intro x hx y hy h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact hs u hu v hv (touch_plain.mp h)

theorem plain_free (w : Word) : free (w.map some) = 0 := by
  induction w <;> simp_all [free]

theorem score_plain (a b : Nat) {d : Nat} {s : Book}
    (h : ∀ w ∈ s, w.length = d) :
    score a b (plain s) = s.length * b^d := by
  induction s with
  | nil => simp [score,plain]
  | cons x s ih =>
    have e := h x (List.mem_cons_self ..)
    have p := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change price a b (x.map some) + score a b (plain s) = _
    rw [p, List.length_cons, Nat.succ_mul]
    simp only [price,plain_free,List.length_map,e,Nat.pow_zero,Nat.sub_zero,Nat.one_mul,
               Nat.add_comm]

theorem blanks_good (n : Nat) : good n (blanks n) := by
  simp [good,blanks]

theorem blanks_free (n : Nat) : free (List.replicate n none) = n := by
  induction n <;> simp_all [List.replicate_succ,free]

theorem score_blanks (a b n : Nat) : score a b (blanks n) = a^n := by
  simp [score,price,blanks,blanks_free]

def pairs (s t : Rows) := s.flatMap fun x => t.map (x ++ ·)

theorem mem_pairs {s t : Rows} {w} :
    w ∈ pairs s t ↔ ∃ a ∈ s, ∃ b ∈ t, a ++ b = w := by
  simp [pairs]

theorem pairs_good {s t : Rows} {m n : Nat} (hs : good m s) (ht : good n t) :
    good (m+n) (pairs s t) := by
  constructor
  · intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_pairs.mp hw
    rw [List.length_append,hs.1 a ha,ht.1 b hb]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact ht.2.imp (fun h e => h ((touch_append rfl).mp e).2)
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ij u hu v hv e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      have eq := (hs.1 s[i] (List.getElem_mem hi)).trans (hs.1 s[j] (List.getElem_mem hj)).symm
      exact List.pairwise_iff_getElem.mp hs.2 i j hi hj ij ((touch_append eq).mp e).1

theorem pairs_separate {s t u v : Rows} {m : Nat}
    (hs : good m s) (hu : good m u) (h : separate s u ∨ separate t v) :
    separate (pairs s t) (pairs u v) := by
  intro p hp q hq near
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_pairs.mp hp
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_pairs.mp hq
  have e := (touch_append ((hs.1 a ha).trans (hu.1 c hc).symm)).mp near
  exact h.elim (fun k => k a ha c hc e.1) (fun k => k b hb d hd e.2)

theorem score_prefix (a b : Nat) (x : Row) (t : Rows) :
    score a b (t.map (x ++ ·)) = price a b x * score a b t := by
  induction t with
  | nil => simp [score]
  | cons y t ih =>
    change price a b (x ++ y) + score a b (t.map (x ++ ·)) =
      price a b x * (price a b y + score a b t)
    rw [price_append,ih,Nat.mul_add]

theorem score_pairs (a b : Nat) (s t : Rows) :
    score a b (pairs s t) = score a b s * score a b t := by
  induction s with
  | nil => simp [score,pairs]
  | cons x s ih =>
    change score a b (t.map (x ++ ·) ++ pairs s t) =
      (price a b x + score a b s) * score a b t
    rw [score_join,score_prefix,ih,Nat.add_mul]

end Seven.Template
