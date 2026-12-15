import Direction

namespace Seven
open Tint
set_option maxHeartbeats 1800000

/-! A row of a replacement book may be certified by an older product
or by membership in the ordinary power. The two cases share a flag
along every product. No equality of the languages is assumed. -/

def Covered (p : Palette) (plain : Bool) (s t : Book) : Prop :=
  if plain then ∀ x ∈ s, shade p.side x = shade p.base x ∧ shade p.base x ≠ star
  else ∀ x ∈ s, x ∈ t

def Factor.intoTest (a b : Factor) (z : Nat) : Bool :=
  if a.prof.size = b.prof.size ∧ a.points = b.points then true else
    (List.range' 0 a.prof.size).all fun i =>
      let j := readSlot z 9 511 i
      decide (j < b.prof.size) && Nat.beq (a.atPos i) (b.atPos j)

theorem Factor.into_ok {a b : Factor} {z} (ok : a.intoTest b z = true) :
    ∀ x ∈ a.words, x ∈ b.words := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  apply List.mem_map.mpr
  unfold Factor.intoTest at ok
  split at ok
  next h =>
    exact ⟨i, h.1 ▸ hi, by simp only [Factor.atPos,h.2]⟩
  next =>
    have step := from_zero (holds_of_all ok) i (List.mem_range.mp hi)
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at step
    exact ⟨_, List.mem_range.mpr step.1, by rw [step.2]⟩

def coverTest (p : Palette) (plain : Bool) (a b : Factor) (z : Nat) : Bool :=
  if plain then Nat.beq (a.body &&& (p.n ||| p.ad)) a.body
  else a.intoTest b z

theorem cover_factor {p : Palette} {plain : Bool} {a b : Factor} {z : Nat}
    (hp : p.ok) (hs : PureSeed p) (ha : a.ok p = true)
    (h : coverTest p plain a b z = true) : Covered p plain a.words b.words := by
  cases plain
  · exact Factor.into_ok h
  · intro w hw
    obtain ⟨x,rfl,hx,hb⟩ := Factor.contains ha hw
    change Nat.beq (a.body &&& (p.n ||| p.ad)) a.body = true at h
    have sub := congrArg (fun v : Nat => v.testBit x) (Nat.beq_eq.mp h)
    simp only [Nat.testBit_and,hb,Bool.true_and] at sub
    rw [shade_single,shade_single]
    exact same_tint hp hs hx sub

theorem cover_times {p : Palette} {flag : Bool} {f g u v : Book}
    (a : Covered p flag f g) (b : Covered p flag u v) :
    Covered p flag (times f u) (times g v) := by
  cases flag
  · intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_times.mp hw
    exact mem_times.mpr ⟨x,a _ hx,y,b _ hy,rfl⟩
  · intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_times.mp hw
    have ax := a x hx
    have by' := b y hy
    rw [shade_append,shade_append,ax.1,by'.1]
    refine ⟨rfl,?_⟩
    generalize ex : shade p.base x = tx
    generalize ey : shade p.base y = ty
    have nx := ax.2
    have ny := by'.2
    rw [ex] at nx
    rw [ey] at ny
    cases tx <;> cases ty <;> simp_all [join]

theorem covered_direction {p : Palette} {m n d : Nat} {s t : Nat → Book}
    {flag : Nat → Bool} {parent : Nat → Nat}
    (hp : p.ok) (hs : Valid d (many m s))
    (cov : ∀ j<n, parent j<m ∧ Covered p (flag j) (t j) (s (parent j))) :
    Cross (out p.side (many m s)) (inn p.side (many n t)) := by
  intro x hx y hy h
  obtain ⟨hy,tag⟩ := List.mem_filter.mp hy
  obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨bound,hc⟩ := cov j (List.mem_range.mp hj)
  cases eq : flag j <;> rw [eq] at hc
  · have mem : y ∈ many m s := List.mem_flatMap.mpr
      ⟨parent j,List.mem_range.mpr bound,hc _ hy⟩
    exact exclusive p.side hs.2 x hx y (List.mem_filter.mpr ⟨mem,tag⟩) h
  · have cond := hc y hy
    have sign : shade p.side x = o := of_decide_eq_true (List.mem_filter.mp hx).2
    have k := match_words (Palette.compatible hp) h
    rw [sign] at k
    have eq' := (k.resolve_left (by decide)).resolve_left cond.2
    exact of_decide_eq_true tag (cond.1.trans eq'.symm)

end Seven
