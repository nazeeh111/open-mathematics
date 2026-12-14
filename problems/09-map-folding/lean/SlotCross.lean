import Terminals

/-! All crossings except between two joins at the outside of passes. -/

namespace ThreeRows.Lift
open Transmission Shape

variable {f : Program} {r : Rank} {w : Stack}
         {s z i j k t u : Nat} {e g : Arrow}
         (h : Placed f r w)

include h

theorem Placed.before_back (hs : s ≤ z) (hz : z ≤ finish f)
    (hi : i < f.p) (hj : j < f.p) (ht : t < 3) (hu : u < 3) :
    w (F f s i t) < w (B f z j u) := by
  by_cases eq : s = z
  · subst s
    exact (h.terminals hz hi hj ht hu).2.2
  · exact h.later (terminal_cells (by omega) hi ht).1 (terminal_cells hz hj hu).2
      (show s < z by omega)

theorem Placed.cut_direction (hs : s < finish f) (hi : i < f.p) (ht : t < 3) :
    w (B f s i t) < w (F f (s+1) i t) :=
  h.later (terminal_cells (Nat.le_of_lt hs) hi ht).2 (terminal_cells hs hi ht).1
    (Nat.lt_succ_self _)

theorem Placed.two_internals (hs : s ≤ finish f) (hz : z ≤ finish f)
    (hi : i < f.p) (hj : j < f.p)
    (he : e ∈ internal f s i) (hg : g ∈ internal f z j) (hp : e.page = g.page) :
    Apart (w ⟨s,i,e.a⟩) (w ⟨s,i,e.b⟩) (w ⟨z,j,g.a⟩) (w ⟨z,j,g.b⟩) := by
  have a := h.arrow hs hi he
  have b := h.arrow hz hj hg
  have x := internal_cells hs hi he
  have y := internal_cells hz hj hg
  rcases Nat.lt_trichotomy s z with lt|eq|gt
  · have := h.later x.2 y.1 lt; unfold Apart; omega
  · subst z; exact h.no_internal hs hi hj he hg hp
  · have := h.later y.2 x.1 gt; unfold Apart; omega

theorem Placed.internal_cut (hs : s ≤ finish f) (hz : z < finish f)
    (hi : i < f.p) (hj : j < f.p) (ht : t < 3)
    (he : e ∈ internal f s i) (hp : e.page = lastPage (style f z)) :
    Apart (w ⟨s,i,e.a⟩) (w ⟨s,i,e.b⟩) (w (B f z j t)) (w (F f (z+1) j t)) := by
  have a := h.arrow hs hi he
  have b := h.cut_direction hz hj ht
  have x := internal_cells hs hi he
  have y := (terminal_cells (Nat.le_of_lt hz) hj ht).2
  have y' := (terminal_cells (s := z+1) hz hj ht).1
  unfold Apart
  by_cases left : s < z
  · have := h.later x.2 y left; omega
  by_cases right : z+1 < s
  · have := h.later y' x.1 right; omega
  by_cases atz : s = z
  · subst s
    have side := (h.exposure hs hi hj ht he).2 hp
    have := h.later x.2 y' (Nat.lt_succ_self _)
    omega
  · have : s = z+1 := by omega
    subst s
    have side := (h.exposure hs hi hj ht he).1 (hp.trans (same_page hz))
    have := h.later y x.1 (Nat.lt_succ_self _)
    omega

theorem Placed.two_cuts (hs : s < finish f) (hz : z < finish f)
    (hi : i < f.p) (hj : j < f.p) (ht : t < 3) (hu : u < 3) :
    Apart (w (B f s i t)) (w (F f (s+1) i t)) (w (B f z j u)) (w (F f (z+1) j u)) := by
  have a := h.cut_direction hs hi ht
  have b := h.cut_direction hz hj hu
  unfold Apart
  rcases Nat.lt_trichotomy s z with lt|eq|gt
  · have := h.before_back (s := s+1) lt (Nat.le_of_lt hz) hi hj ht hu; omega
  · subst z
    have x := h.across hs hi hj ht hu
    have y := h.across hs hj hi hu ht
    omega
  · have := h.before_back (s := z+1) gt (Nat.le_of_lt hs) hj hi hu ht; omega

theorem Placed.internal_end (hs : s ≤ finish f) (hi : i < f.p)
    (hj : j < f.p) (hk : k < f.p) (ht : t < 3)
    (he : e ∈ internal f s i) (hp : e.page = 1) (left : Bool) :
    Apart (w ⟨s,i,e.a⟩) (w ⟨s,i,e.b⟩)
      (w (endCell f left j t)) (w (endCell f left k t)) := by
  have x := internal_cells hs hi he
  unfold Apart
  cases left
  · simp only [endCell,Bool.false_eq_true,if_false]
    by_cases eq : s = finish f
    · subst s
      have page : e.page = lastPage (style f (finish f)) := by simp [hp,last,lastPage]
      have a := (h.exposure hs hi hj ht he).2 page
      have b := (h.exposure hs hi hk ht he).2 page
      omega
    · have lt : s < finish f := by omega
      have a := h.later x.2 (terminal_cells (Nat.le_refl _) hj ht).2 lt
      have b := h.later x.2 (terminal_cells (Nat.le_refl _) hk ht).2 lt
      omega
  · simp only [endCell,if_true]
    by_cases eq : s = 0
    · subst s
      have page : e.page = firstPage (style f 0) := by simp [hp,first,firstPage]
      have a := (h.exposure hs hi hj ht he).1 page
      have b := (h.exposure hs hi hk ht he).1 page
      omega
    · have lt : 0 < s := by omega
      have a := h.later (terminal_cells (Nat.zero_le _) hj ht).1 x.1 lt
      have b := h.later (terminal_cells (Nat.zero_le _) hk ht).1 x.1 lt
      omega

theorem Placed.cut_end (hs : s < finish f) (hi : i < f.p) (ht : t < 3)
    (hj : j < f.p) (hk : k < f.p) (hu : u < 3) (left : Bool) :
    Apart (w (B f s i t)) (w (F f (s+1) i t))
      (w (endCell f left j u)) (w (endCell f left k u)) := by
  unfold Apart
  cases left
  · simp only [endCell,Bool.false_eq_true,if_false]
    have a := h.before_back (s := s+1) hs (Nat.le_refl _) hi hj ht hu
    have b := h.before_back (s := s+1) hs (Nat.le_refl _) hi hk ht hu
    omega
  · simp only [endCell,if_true]
    have a := h.before_back (Nat.zero_le _) (Nat.le_of_lt hs) hj hi hu ht
    have b := h.before_back (Nat.zero_le _) (Nat.le_of_lt hs) hk hi hu ht
    omega

end ThreeRows.Lift
