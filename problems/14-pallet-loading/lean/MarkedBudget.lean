import MarkedPairs

/-! Counts for one sweep. The two histories on one restored line share
the same area budget. The number of such lines outside the marked set
is bounded by twice the vacancy count, even if the last line is empty. -/

namespace PalletLoading.Marked
open List

def cost (flag : Bool) := if flag then 1 else 0

def rankFields : List Record → ℕ
  | [] => 0
  | r::rs => r.before.length + r.after.length + rankFields rs

def events : List Record → ℕ
  | [] => 0
  | r::rs => cost (needed r.marked rs) + events rs

def pairs : List Record → ℕ
  | [] => 0
  | r::rs => r.history.length + pairs rs

def vacancies (h w : ℕ) : List Line → ℕ
  | [] => 0
  | p::ps => (vacancy h w p).length + vacancies h w ps

def marks : List Line → ℕ
  | [] => 0
  | p::ps => cost p.marked + marks ps

def boundedHeight (a b H : ℕ) (ps : List Row) : Prop :=
  ∀ p ∈ ps, height a b p.primary.pieces ≤ H

variable {a b h w t H : ℕ} {xs ys : Origins} {ps : List Row}

theorem rank_count (h w : ℕ) (p : Line) (qs : List Line) :
    rankFields (encode h w p qs) ≤ (vacancy h w p).length + 2 * vacancies h w qs := by
  induction qs generalizing p with
  | nil => simp [encode,rankFields]
  | cons q qs ih =>
    specialize ih q
    simp only [encode,rankFields,note,ranks,vacancyRanks,vacancies,vacancy,length_map] at ih ⊢
    omega

private theorem charge (r : Record) (rs : List Record) :
    cost (needed r.marked rs) ≤ cost r.marked + cost (incoming rs) ∧
    cost (incoming (r::rs)) ≤ r.before.length + r.after.length := by
  constructor
  · unfold needed cost
    cases r.marked <;> cases incoming rs <;> decide
  · by_cases zero : r.before = [] ∧ r.after = []
    · simp [incoming,cost,dirty,zero.1,zero.2]
    · have h : 0 < r.before.length + r.after.length := by
        by_contra! e
        have a : r.before.length = 0 := by omega
        have b : r.after.length = 0 := by omega
        exact zero ⟨length_eq_zero_iff.mp a,length_eq_zero_iff.mp b⟩
      simp [incoming,cost,dirty,zero]
      exact h

theorem event_count (h w : ℕ) (p : Line) (qs : List Line) :
    events (encode h w p qs) + cost (incoming (encode h w p qs)) ≤
     marks qs + rankFields (encode h w p qs) := by
  induction qs generalizing p with
  | nil => simp [events,encode,incoming,cost,marks,rankFields]
  | cons q qs ih =>
    let tail := encode h w q qs
    let r := note h w p q (needed q.marked tail)
    obtain ⟨e,f⟩ := charge r tail
    have same : r.marked = q.marked := rfl
    specialize ih q
    change events tail + cost (incoming tail) ≤ marks qs + rankFields tail at ih
    change events (r::tail) + cost (incoming (r::tail)) ≤
      marks (q::qs) + rankFields (r::tail)
    rw [events,marks,rankFields,← same]
    omega

theorem restoration_count (h w : ℕ) (qs : List Line) :
    events (encode h w bottom qs) ≤ marks qs + 2 * vacancies h w qs := by
  have k := event_count h w bottom qs
  have m := rank_count h w bottom qs
  rw [show vacancy h w bottom = [] from rfl,length_nil,zero_add] at m
  omega

theorem pair_vacancy (a b : ℕ) (p : Row) :
    vacancy b a p.secondary = vacancy a b p.primary := holes_agree _ _ _ _

private theorem is_dirty (u v : Word) :
    dirty u v = decide (0 < u.length + v.length) := by
  unfold dirty
  congr 1
  apply propext
  rw [← length_eq_zero_iff,← length_eq_zero_iff]
  omega

theorem same_trigger (a b : ℕ) (p : Row) (qs : List Row) :
    incoming (encode a b p.primary (qs.map Row.primary)) =
    incoming (encode b a p.secondary (qs.map Row.secondary)) := by
  cases qs with
  | nil => rfl
  | cons q qs =>
    simp only [map_cons,encode,incoming,note,is_dirty]
    have size (x y : ℕ) (r s : Line) : (ranks x y r s).length = (vacancy x y s).length :=
      by simp [ranks,vacancyRanks,vacancy]
    simp only [size,pair_vacancy]

private theorem history_cost (pa : 0 < a) (pb : 0 < b)
    (okA : Consistent a b xs t (ps.map Row.primary))
    (okB : Consistent b a ys t (ps.map Row.secondary)) (bound : boundedHeight a b H ps)
    (prevA prevB : Line) :
    let U := encode a b prevA (ps.map Row.primary)
    let V := encode b a prevB (ps.map Row.secondary)
    pairs U + pairs V ≤ events U * (H / (a*b)) := by
  induction ps generalizing t prevA prevB with
  | nil => simp [pairs,encode,events]
  | cons r ps ih =>
    rw [map_cons,Consistent] at okA okB
    obtain ⟨fa,ta⟩ := okA
    obtain ⟨fb,tb⟩ := okB
    obtain ⟨one,more⟩ : height a b r.primary.pieces ≤ H ∧ boundedHeight a b H ps := by
      simpa [boundedHeight] using bound
    have width : a*(word r.primary.pieces).length + b*(word r.secondary.pieces).length ≤ H := by
      have whole : height a b r.primary.pieces =
        a*(word r.primary.pieces).length + b*(word r.secondary.pieces).length +
        (vacancy a b r.primary).length := coverage _ _ _ _
      omega
    have mx := bounded pb pa (fa.valid pb) (fb.valid pa) width
    have small := ih ta tb more r.primary r.secondary
    let U := encode a b r.primary (ps.map Row.primary)
    let V := encode b a r.secondary (ps.map Row.secondary)
    let k := needed r.marked U
    have flags : needed r.secondary.marked V = k := by
      unfold k needed U V
      rw [same_trigger]
      rfl
    have flags' : needed r.primary.marked U = k := rfl
    change pairs U + pairs V ≤ events U * (H/(a*b)) at small
    dsimp only
    rw [map_cons,map_cons,encode,encode,pairs,pairs,events]
    change (note a b prevA r.primary (needed r.primary.marked U)).history.length + pairs U +
       ((note b a prevB r.secondary (needed r.secondary.marked V)).history.length + pairs V)
        ≤ (cost (needed r.primary.marked U)+events U) * (H/(a*b))
    rw [flags,flags',Nat.add_mul]
    cases k <;> simp only [note,cost,Bool.false_eq_true,if_false,if_true,length_nil,zero_mul,one_mul] <;>
      omega

/-- For M marked lines, K vacancies and q = floor(H/(ab)), at most
(M+2K)q insertion records are used in the two projections together. -/
theorem pair_budget (pa : 0 < a) (pb : 0 < b)
    (ok : Uniform a b xs ys ps) (bound : boundedHeight a b H ps) :
    pairs (encode a b bottom (ps.map Row.primary)) +
    pairs (encode b a bottom (ps.map Row.secondary)) ≤
    (marks (ps.map Row.primary) + 2 * vacancies a b (ps.map Row.primary)) * (H / (a*b)) :=
  (history_cost pa pb ok.1 ok.2 bound bottom bottom).trans
    (Nat.mul_le_mul_right _ (restoration_count _ _ _))


theorem order_length (s : Profile) :
    (order s).length = (word (s.map Entry.first)).length +
      (word (s.map Entry.second)).length := by
  unfold order word
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases x <;> simp [Entry.first,Entry.second,Entry.bit,Piece.phase] at ih ⊢ <;> omega

def bits : List Request → ℕ
  | [] => 0
  | r::rs => r.orderBits.length + bits rs

theorem orientation_count (pa : 0 < a) (ab : a ≤ b) (heightOK : boundedHeight a b H ps) :
    bits (ps.map (header a b)) ≤ marks (ps.map Row.primary) * (H/a) := by
  induction ps with
  | nil => simp [bits,marks]
  | cons r ps ih =>
    obtain ⟨one,more⟩ : height a b r.primary.pieces ≤ H ∧ boundedHeight a b H ps := by
      simpa [boundedHeight] using heightOK
    specialize ih more
    have localBound : (order r.profile).length ≤ H/a := by
      apply (Nat.le_div_iff_mul_le pa).mpr
      rw [order_length,Nat.mul_comm,Nat.mul_add]
      have cover := coverage a b r.lo r.profile
      change height a b (r.profile.map Entry.first) ≤ H at one
      have le := Nat.mul_le_mul_right (word (r.profile.map Entry.second)).length ab
      omega
    rw [map_cons,map_cons,marks,bits,Nat.add_mul]
    have same : r.primary.marked = r.marked := rfl
    rw [same]
    exact Nat.add_le_add (by cases e : r.marked <;> simp [header,cost,e,localBound]) ih

theorem pair_counts (a b : ℕ) (ps : List Row) :
    marks (ps.map Row.secondary) = marks (ps.map Row.primary) ∧
    vacancies b a (ps.map Row.secondary) = vacancies a b (ps.map Row.primary) := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons q ps ih =>
    rw [map_cons,map_cons,marks,marks,vacancies,vacancies,pair_vacancy,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

/-- Vacancy coordinate fields are external. All other integer fields
are included. At q = 0 the number of records is public in advance. -/
def integerFields (q : ℕ) (rs : List Record) : ℕ :=
  rankFields rs + (if q = 0 then 0 else events rs) + 2 * pairs rs

theorem pair_fields (pa : 0 < a) (pb : 0 < b)
    (ok : Uniform a b xs ys ps) (bound : boundedHeight a b H ps) :
    let U := encode a b bottom (ps.map Row.primary)
    let V := encode b a bottom (ps.map Row.secondary)
    let k := vacancies a b (ps.map Row.primary)
    let m := marks (ps.map Row.primary)
    let q := H/(a*b)
    integerFields q U + integerFields q V ≤
      4*k + (if q = 0 then 0 else 2*(m+2*k)*(1+q)) := by
  obtain ⟨em,ek⟩ := pair_counts a b ps
  have s := pair_budget pa pb ok bound
  have l := restoration_count a b (ps.map Row.primary)
  have r := restoration_count b a (ps.map Row.secondary)
  have f := rank_count a b bottom (ps.map Row.primary)
  have g := rank_count b a bottom (ps.map Row.secondary)
  rw [em,ek] at r
  rw [show vacancy a b bottom = [] from rfl,length_nil,zero_add] at f
  rw [show vacancy b a bottom = [] from rfl,length_nil,zero_add,ek] at g
  dsimp only [integerFields]
  by_cases d : H/(a*b) = 0
  · simp only [d,if_true,Nat.mul_zero] at s ⊢
    omega
  · simp only [if_neg d]
    rw [Nat.mul_assoc, Nat.mul_add (marks _ + 2 * vacancies _ _ _) 1 _,Nat.mul_one]
    omega

end PalletLoading.Marked
