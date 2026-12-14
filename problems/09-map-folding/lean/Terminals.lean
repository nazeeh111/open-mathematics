import Assemble

namespace ThreeRows.Lift
open Transmission Shape

variable {f : Program} {r : Rank} {w : Stack}
         {s i j t u : Nat} {e g : Arrow}

theorem internal_cells (hs : s ≤ finish f) (hi : i < f.p)
    (he : e ∈ internal f s i) : IsCell f ⟨s,i,e.a⟩ ∧ IsCell f ⟨s,i,e.b⟩ := by
  rw [in_piece f (fun _ => 0)] at he
  have b := (within _).2.1 _ he
  simp only [IsCell,hs,hi,true_and,width_piece f (fun _ => 0)]
  exact b

theorem Placed.injective (h : Placed f r w) (p : FeasibleReading f r) {x y : Cell}
    (hx : IsCell f x) (hy : IsCell f y) (eq : w x = w y) : x = y := by
  have same : x.s = y.s := by
    rcases Nat.lt_trichotomy x.s y.s with a|a|a
    · have := h.later hx hy a; omega
    · exact a
    · have := h.later hy hx a; omega
  rcases x with ⟨s,i,x⟩
  rcases y with ⟨s',j,y⟩
  change s = s' at same
  subst s'
  obtain ⟨hs,hi,bx⟩ := hx
  obtain ⟨_,hj,by'⟩ := hy
  simp only [width_piece f r] at bx by'
  obtain ⟨idx,xy⟩ := (h.pair hs hi hj).1 x bx y by' eq
  have ij : i = j := by
    by_cases a : i = j
    · exact a
    · exact False.elim (p.distinct i j hi hj a idx)
  rw [ij,xy]

theorem Placed.arrow (h : Placed f r w) (hs : s ≤ finish f) (hi : i < f.p)
    (he : e ∈ internal f s i) : w ⟨s,i,e.a⟩ < w ⟨s,i,e.b⟩ := by
  rw [in_piece f r] at he
  exact (h.pair hs hi hi).2.1 e he

def Apart (a b c d : Nat) :=
  ¬ (a < c ∧ c < b ∧ b < d) ∧ ¬ (c < a ∧ a < d ∧ d < b)

theorem Apart.swap {a b c d} (h : Apart a b c d) : Apart c d a b := ⟨h.2,h.1⟩

theorem Placed.no_internal (h : Placed f r w) (hs : s ≤ finish f) (hi : i < f.p)
    (hj : j < f.p) (he : e ∈ internal f s i) (hg : g ∈ internal f s j)
    (eq : e.page = g.page) : Apart (w ⟨s,i,e.a⟩) (w ⟨s,i,e.b⟩) (w ⟨s,j,g.a⟩) (w ⟨s,j,g.b⟩) := by
  rw [in_piece f r] at he hg
  exact ⟨(h.pair hs hi hj).2.2.1 e he g hg eq,
    (h.pair hs hj hi).2.2.1 g hg e he eq.symm⟩

theorem Placed.exposure (h : Placed f r w) (hs : s ≤ finish f) (hi : i < f.p)
    (hj : j < f.p) (ht : t < 3) (he : e ∈ internal f s i) :
    (e.page = firstPage (style f s) →
      w (F f s j t) < w ⟨s,i,e.a⟩ ∨ w ⟨s,i,e.b⟩ < w (F f s j t)) ∧
    (e.page = lastPage (style f s) →
      w (B f s j t) < w ⟨s,i,e.a⟩ ∨ w ⟨s,i,e.b⟩ < w (B f s j t)) := by
  rw [in_piece f r] at he
  have b := (h.pair hs hi hj).2.2.2.1 e he t ht
  simpa only [F,B,front,back,width_piece f r,choose_shape] using b

theorem Placed.terminals (h : Placed f r w) (hs : s ≤ finish f) (hi : i < f.p)
    (hj : j < f.p) (ht : t < 3) (hu : u < 3) :
    (w (F f s i t) < w (F f s j u) ↔ earlier (style f s != up) t (r i) u (r j)) ∧
    (w (B f s i t) < w (B f s j u) ↔ earlier (style f s == down) t (r i) u (r j)) ∧
    w (F f s i t) < w (B f s j u) := by
  have b := (h.pair hs hi hj).2.2.2.2 t ht u hu
  simpa only [F,B,front,back,width_piece f r,choose_shape] using b

theorem earlier_opposite (d : Bool) (i j : Nat) (ht : t < 3) (hu : u < 3) :
    earlier d t i u j ↔ earlier (!d) u j t i := by
  cases d <;> simp [earlier] <;> split <;> split <;> omega

theorem Placed.across (h : Placed f r w) (hs : s < finish f)
    (hi : i < f.p) (hj : j < f.p) (ht : t < 3) (hu : u < 3) :
    w (B f s i t) < w (B f s j u) ↔ w (F f (s+1) j u) < w (F f (s+1) i t) := by
  have close : (style f (s+1) != up) = !(style f s == down) := by
    have adj := consecutive hs
    cases hx : style f s <;> cases hy : style f (s+1) <;> simp [hx,hy] at adj ⊢ <;> decide
  rw [(h.terminals (Nat.le_of_lt hs) hi hj ht hu).2.1,
      (h.terminals hs hj hi hu ht).1,close]
  exact earlier_opposite _ _ _ ht hu

theorem Placed.end_order (h : Placed f r w) (left : Bool)
    (hi : i < f.p) (hj : j < f.p) (ht : t < 3) (hu : u < 3) :
    w (endCell f left i t) < w (endCell f left j u) ↔ earlier (!left) t (r i) u (r j) := by
  cases left
  · simpa only [endCell, Bool.false_eq_true, if_false, last, Bool.not_false, beq_self_eq_true]
      using (h.terminals (Nat.le_refl (finish f)) hi hj ht hu).2.1
  · simpa [endCell,first] using (h.terminals (Nat.zero_le (finish f)) hi hj ht hu).1

theorem end_cells (f : Program) (left : Bool) (hi : i < f.p) (ht : t < 3) :
    IsCell f (endCell f left i t) := by
  cases left
  · exact (terminal_cells (Nat.le_refl _) hi ht).2
  · exact (terminal_cells (Nat.zero_le _) hi ht).1

theorem pass_bounds (f : Program) (t : Nat) (hi : i+1 < f.p) :
    lowPass f i t < f.p ∧ highPass f i t < f.p := by
  obtain ⟨a,b,_⟩ := Transmission.ends hi
  unfold lowPass highPass
  split <;> simp [a,b]

theorem Placed.end_direction (h : Placed f r w) (p : FeasibleReading f r)
    (hi : i+1 < f.p) (ht : t < 3) :
    w (endCell f (i%2 == 1) (lowPass f i t) t) <
      w (endCell f (i%2 == 1) (highPass f i t) t) := by
  obtain ⟨a,b⟩ := pass_bounds f t hi
  rw [h.end_order _ a b ht ht]
  have lt := p.directions i hi
  unfold lowPass highPass mirrorRow
  cases e : (i%2 == 1) <;> simp [earlier] <;> split <;> split <;> omega

end ThreeRows.Lift
