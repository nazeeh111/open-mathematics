import LimbBand

namespace Morgan.Bank.Road
open Arches Sweep

def shade (r : Road) (a : Nat) : Int := if r.dir a then 1 else -1
def fringe (r : Road) (a b k : Nat) :=
  r.around b k - r.around a k - if k=a then r.shade a else 0

variable {r : Road} {i j a b k x : Nat}

theorem Good.chain (g : r.Good) (l : a≤r.len) (m : k≤r.len) (u : b≤r.len)
    (s : r.contains a b) (t : r.contains k b) (d : k≠a) (f : ¬r.contains k a) :
    r.contains a k := by
  have h := mt (through_wall (a:=false) g m l d).mp f
  have e := mt (through_wall (a:=true) g m l d).mp f
  have w := g.ne (a:=false) (b:=false) m l (.inl d)
  have z := g.ne (a:=true) (b:=false) m l (.inl d)
  have v := g.ne (a:=false) (b:=true) m l (.inl d)
  have y := g.ne (a:=true) (b:=true) m l (.inl d)
  have := g.order u
  rw [Road.contains] at s t ⊢
  unfold lo hi at s t ⊢
  unfold inside at h e
  omega

theorem Door.between (d : r.Door i j a b) (g : r.Good)
    (l : k≤r.len) (z : r.fringe a b k ≠ 0) : r.sandwich a b k := by
  unfold fringe at z
  by_cases f : k=a
  · subst k
    rw [on_shadow d.nested,off_shadow (show ¬r.contains a a by unfold contains;omega),
      if_pos rfl,Int.sub_zero,shade,Int.sub_self] at z
    contradiction
  rw [if_neg f,Int.sub_zero] at z
  by_cases h : r.contains k a
  · rw [on_shadow (h.trans d.nested),on_shadow h,Int.sub_self] at z
    contradiction
  by_cases t : r.contains k b
  · exact ⟨g.chain (d.start.bound d.upper) l (d.foot.bound d.lower) d.nested t f h,t⟩
  rw [off_shadow t,off_shadow h,Int.sub_zero] at z
  contradiction

theorem sandwich.fringe (v : r.sandwich a b k) : r.fringe a b k = r.shade k := by
  have f := v.1.1
  rw [Road.fringe,on_shadow v.2,off_shadow (show ¬r.contains k a from fun h => Nat.lt_asymm f h.1),
    if_neg (show k≠a by rintro rfl;omega),Int.sub_zero,Int.sub_zero];rfl

theorem Door.zero_pair (d : r.Door i j a b) (g : r.Good)
    (l : k<r.len) (p : i%2=k%2) :
    r.fringe a b k + r.fringe a b (k+1) = 0 := by
  suffices (r.sandwich a b k ∧ r.sandwich a b (k+1) ∧ ¬r.straight k) ∨
      (r.fringe a b k = 0 ∧ r.fringe a b (k+1) = 0) by
    rcases this with ⟨s,t,f⟩|⟨s,t⟩
    · rw [s.fringe,t.fringe]
      unfold straight at f
      unfold shade
      cases u : r.dir k <;> cases v : r.dir (k+1) <;> simp [u,v] at f ⊢
    rw [s,t,Int.add_zero]
  by_cases f : r.fringe a b k=0
  · by_cases e : r.fringe a b (k+1)=0
    · exact .inr ⟨f,e⟩
    exact .inl (d.turn g l p (.inr rfl) (d.between g l e))
  exact .inl (d.turn g l p (.inl rfl) (d.between g (Nat.le_of_lt l) f))

theorem Door.prefix_of_parity (d : r.Door i j a b) (g : r.Good)
    (l : k≤r.len) (p : i%2=k%2) :
    total (r.fringe a b) k = total (r.fringe a b) (i%2) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [show i%2=0 by omega]
    | 1 => rw [show i%2=1 by omega]
    | k+2 =>
      have e : i%2=k%2 := by omega
      rw [total_step,total_step,Int.add_assoc,d.zero_pair g (by omega) e,Int.add_zero]
      exact ih k (by omega) (by omega) e

theorem Door.prefix_of_pulse (d : r.Door i j a b) (g : r.Good)
    (l : k<r.len) (p : r.straight k) :
    total (r.fringe a b) (k+1) = total (r.fringe a b) (i%2) := by
  by_cases q : i%2=k%2
  · have y : r.fringe a b k=0 := Classical.byContradiction fun h =>
      (d.turn g l q (.inl rfl) (d.between g (Nat.le_of_lt l) h)).2.2 p
    rw [total_step,y,Int.add_zero,d.prefix_of_parity g (Nat.le_of_lt l) q]
  exact d.prefix_of_parity g l (by omega)

end Morgan.Bank.Road
