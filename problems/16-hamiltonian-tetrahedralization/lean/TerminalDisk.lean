import Std

/-! Split a path at an outside vertex and read each half outwards. Its
two terminal labels are the original global endpoints. A departure from
the disk completes one visit missing both endpoints. -/
namespace TerminalDisk

inductive Site | outside | major | minor deriving DecidableEq
open Site

def maj : Site → Nat | major => 1 | _ => 0
def mino : Site → Nat | minor => 1 | _ => 0
def inside (a : Site) := maj a + mino a
def cut (a b : Site) := if inside a = inside b then 0 else 1
def depart (a b : Site) := if inside a = 1 ∧ inside b = 0 then 1 else 0

/-- Internal edges join the two colors. Every crossing has its disk end
at a vertex of the major color. Outside edges are unrestricted. -/
def permitted : Site → Site → Prop
  | outside, outside | outside, major | major, outside
  | major, minor | minor, major => True
  | _, _ => False

def legal (a : Site) : List Site → Prop
  | [] => True
  | b :: t => permitted a b ∧ legal b t

def edges (w : Site → Site → Nat) (a : Site) : List Site → Nat
  | [] => 0
  | b :: t => w a b + edges w b t

def last (a : Site) : List Site → Site
  | [] => a
  | b :: t => last b t

def occ (w : Site → Nat) (t : List Site) := (t.map w).sum

theorem degree (a : Site) (t : List Site) (h : legal a t) :
    edges cut a t + 2 * occ mino t + maj (last a t) + mino a =
    2 * occ maj t + mino (last a t) + maj a := by
  induction t generalizing a with
  | nil => simp [edges, occ, last]; omega
  | cons b t ih =>
    obtain ⟨hab, ht⟩ := h
    have eq := ih b ht
    simp only [edges, last, occ, List.map_cons, List.sum_cons] at *
    cases a <;> cases b <;> simp [permitted, cut, inside, maj, mino] at * <;> omega

theorem crossing (a : Site) (t : List Site) :
    edges cut a t + inside a = 2 * edges depart a t + inside (last a t) := by
  induction t generalizing a with
  | nil => simp [edges, last]
  | cons b t ih =>
    have eq := ih b
    simp only [edges, last] at *
    cases a <;> cases b <;> simp [cut, depart, inside, maj, mino] at * <;> omega

theorem meets (t : List Site) (pos : 0 < occ maj t + occ mino t) :
    0 < edges cut outside t := by
  induction t with
  | nil => simp [occ] at pos
  | cons b t ih =>
    cases b <;> simp [edges, occ, maj, mino, cut, inside] at *
    all_goals first | exact ih pos | omega

/-- Two rays with a shared outside pivot specify the full path in reverse
order on the first ray followed by forward order on the second. -/
structure Split where
  left : List Site
  right : List Site

def used (P : Split) (w : Site → Site → Nat) :=
  edges w outside P.left + edges w outside P.right
def count (P : Split) (w : Site → Nat) := occ w P.left + occ w P.right
def ends (P : Split) (w : Site → Nat) := w (last outside P.left) + w (last outside P.right)

theorem cut_identity (P : Split) :
    used P cut = 2 * used P depart + ends P maj + ends P mino := by
  have h := crossing outside P.left
  have j := crossing outside P.right
  simp [used, ends, inside, maj, mino] at *
  omega

theorem balanced_degree (P : Split) (hl : legal outside P.left) (hr : legal outside P.right)
    (bal : count P maj = count P mino) :
    used P cut + ends P maj = ends P mino := by
  have h := degree outside P.left hl
  have j := degree outside P.right hr
  simp [count, used, ends, maj, mino] at *
  omega

theorem terminal_disk (P : Split) (hl : legal outside P.left) (hr : legal outside P.right)
    (bal : count P maj = count P mino) (nonempty : 0 < count P maj + count P mino) :
    used P depart = 0 ∧ ends P maj = 0 ∧ 0 < ends P mino := by
  have h := cut_identity P
  have j := balanced_degree P hl hr bal
  have k : 0 < used P cut := by
    unfold count at nonempty
    unfold used
    by_cases z : 0 < occ maj P.left + occ mino P.left
    · have := meets P.left z; omega
    · have := meets P.right (by omega); omega
  omega

theorem two_endpoints_three_crossings (P : Split)
    (h : ends P maj + ends P mino = 2) (k : used P cut ≤ 3) :
    used P depart = 0 := by
  have := cut_identity P
  omega

theorem one_crossing (P : Split) (k : used P cut ≤ 1) : used P depart = 0 := by
  have := cut_identity P
  omega

#print axioms cut_identity
#print axioms terminal_disk
#print axioms two_endpoints_three_crossings
#print axioms one_crossing
end TerminalDisk
