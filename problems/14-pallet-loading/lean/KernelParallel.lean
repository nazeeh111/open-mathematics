import KernelSort

/-! Sorting an interleaving by simultaneous adjacent exchanges.
For a wide band with t preceding tall bands and r wide bands behind
it, charge t+r when t is positive. Each parallel round lowers the
maximum charge. A blocked wide band is covered by the previous wide
band's larger charge. -/

namespace PalletLoading.Waste.Relay.Parallel
open Relay

def round : Bands → Bands
  | [] => []
  | .wid i::w => .wid i::round w
  | [.tal i] => [.tal i]
  | .tal i::.wid j::w => .wid j::.tal i::round w
  | .tal i::.tal j::w => .tal i::round (.tal j::w)

def Under (n : ℕ) : ℕ → Bands → Prop
  | _, [] => True
  | t, .wid _::w => (t=0 ∨ t+(wides w).length≤n) ∧ Under n t w
  | t, .tal _::w => Under n (t+1) w

variable {a b t n : ℕ} {u : Bands}

theorem begin_under (u : Bands) (bound : t+u.length≤n) : Under n t u := by
  induction u generalizing t with
  | nil => trivial
  | cons x u ih =>
    rw [List.length_cons] at bound
    cases x with
    | tal i => exact ih (by omega)
    | wid i =>
      have eq := lengths u
      exact ⟨Or.inr (by omega),ih (by omega)⟩

private theorem first_wide (h : Under n t u) (ht : 0<t) (hw : 0<(wides u).length) :
    t+(wides u).length≤n+1 := by
  induction u generalizing t with
  | nil => simp [wides] at hw
  | cons x u ih =>
    cases x with
    | tal i =>
      have z := ih (show Under n (t+1) u from h) (by omega) hw
      simp only [wides]
      omega
    | wid i =>
      rw [Under] at h
      simp only [wides,List.length_cons]
      omega

private theorem projections (u : Bands) :
    wides (round u)=wides u ∧ talls (round u)=talls u := by
  induction u using round.induct <;> simp_all only [round,wides,talls,and_self,List.cons.injEq,
    true_and]

private theorem decrease (u : Bands) (t n : ℕ) (h : Under (n+1) t u)
    (extra : 0<t → 0<(wides u).length → t+(wides u).length≤n+1) :
    Under n t (round u) := by
  induction u using round.induct generalizing t with
  | case1 => trivial
  | case2 i u ih =>
    rw [Under] at h
    rw [round,Under,(projections u).1]
    simp only [wides,List.length_cons] at extra
    constructor
    · by_cases z : t=0
      · exact Or.inl z
      have e := extra (by omega) (by omega)
      omega
    · exact ih t h.2 (fun _ _ => by omega)
  | case3 i => exact True.intro
  | case4 i j u ih =>
    simp only [Under] at h
    simp only [round,Under,(projections u).1,wides]
    exact ⟨Or.inr (by omega),ih (t+1) h.2 (fun _ _ => by omega)⟩
  | case5 i j u ih =>
    rw [round,Under]
    have tail : Under (n+1) (t+1) (.tal j::u) := h
    apply ih _ tail
    intro _ positive
    have f := first_wide (show Under (n+1) (t+1+1) u from tail) (by omega) positive
    rw [wides]
    omega

private theorem only_tall (u : Bands) (empty : (wides u).length=0) :
    u=Tall (talls u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | wid i => simp [wides] at empty
    | tal i => exact congrArg (List.cons (.tal i)) (ih empty)

private theorem sorted (h : Under 0 0 u) : u=Wide (wides u)++Tall (talls u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | wid i => exact congrArg (List.cons (.wid i)) (ih h.2)
    | tal i =>
      have empty : (wides u).length=0 := by
        by_contra bad
        have := first_wide (show Under 0 1 u from h) (by decide) (by omega)
        omega
      have eq := only_tall u empty
      rw [wides,talls,List.length_eq_zero_iff.mp empty]
      exact congrArg (List.cons (.tal i)) eq

theorem execute (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (u : Bands) :
    Both a b u (round u) 2 := by
  induction u using round.induct with
  | case1 => exact (Both.same _).pad (by decide)
  | case2 i u ih => exact ih.left [.wid i]
  | case3 i => exact (Both.same _).pad (by decide)
  | case4 i j u ih => exact (exchange ha hb cop j i).back.append ih
  | case5 i j u ih => exact ih.left [.tal i]

private theorem finish (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (h : Under n 0 u) :
    Both a b u (Wide (wides u)++Tall (talls u)) (2*n) := by
  induction n generalizing u with
  | zero =>
    have eq := sorted h
    rw [← eq,mul_zero]
    exact Both.same _
  | succ n ih =>
    have f := ih (decrease u 0 n h (by omega))
    rw [(projections u).1,(projections u).2] at f
    exact ((execute ha hb cop u).join f).pad (by omega)

theorem arrange (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (u : Bands) :
    Both a b u (Wide (wides u)++Tall (talls u)) (2*u.length) :=
  finish ha hb cop (begin_under _ (by omega))

private theorem sorted_projections (X Y : List ℕ) :
    wides (Tall Y++Wide X)=X ∧ talls (Tall Y++Wide X)=Y := by
  induction Y with
  | nil =>
    induction X with
    | nil => exact ⟨rfl,rfl⟩
    | cons i X ih => exact ⟨congrArg (List.cons i) ih.1,ih.2⟩
  | cons i Y ih => exact ⟨ih.1,congrArg (List.cons i) ih.2⟩

theorem merge (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (X Y : List ℕ) :
    Both a b (Tall Y++Wide X) (Wide X++Tall Y) (2*(Y.length+X.length)) := by
  have h := arrange ha hb cop (Tall Y++Wide X)
  rw [(sorted_projections X Y).1,(sorted_projections X Y).2] at h
  simpa [Wide,Tall] using h

#print axioms execute
#print axioms arrange
#print axioms merge
end PalletLoading.Waste.Relay.Parallel
