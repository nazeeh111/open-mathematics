import PinnedRanks

/-! The packed satisfying order has exactly the rank intervals
needed for the local changes. -/
namespace ThreeRows.Pins
open Stamps Encoding Transmission

variable {t l : Nat} {f : Formula t l} {s : Setting t} {v : Fin t → Bool}
    {r : Rank} {b : Bool} {i : Fin t} {k : Nat}

theorem table_places : ∀ u : Bool,
    (∀ j < 10, (base u ≤ j ∧ j < base u+4) →
      (if u then 1 else 2) ≤ vrank u j ∧ vrank u j < (if u then 1 else 2)+4) ∧
    (∀ a < 4, ∃ j < 10, (base u ≤ j ∧ j < base u+4) ∧
        vrank u j = (if u then 1 else 2)+a) := by decide +kernel

theorem pack_order (l : Nat) (v : Fin t → Bool) (i : Fin t) (x y : Nat)
    (hx : x < 10) (hy : y < 10) :
    let p := pack 2 (middle t l) (fun j => vrank (v j))
    (p i x < p i y ↔ vrank (v i) x < vrank (v i) y) := by
  have a := (variable_templates (v i)).2.1 x hx
  have d := (variable_templates (v i)).2.1 y hy
  simp only [pack,middle,count] at *
  split <;> split <;> omega

theorem ready (f : Formula t l) (sat : Possible f s) :
    ∃ r, FeasibleReading (program f) r ∧ Prepared s l r := by
  obtain ⟨u,model,pins⟩ := sat
  obtain ⟨w,sol⟩ := complete_packed f u model
  have old := from_solution sol
  let a := pack 2 (middle t l) (fun j => vrank (u j))
  let r := flatten (top t l) 0 a w
  have co := flattened (top t l) 0 a w
  refine ⟨r,old,old.distinct,?_,?_⟩
  · intro i b p
    have eq := pins i b p
    subst b
    have range (k : Nat) (hk : moves (u i) k) : k < 10 := by
      have := small_base (u i)
      unfold moves at hk
      omega
    have rank (k : Nat) (hk : moves (u i) k) :
        r (V i k) = 20*i.val + vrank (u i) k + 1 := by
      have e := (table_places (u i)).1 k (range k hk) hk
      change flatten _ _ _ _ _ = _
      rw [co.variableRank i k (range k hk)]
      simp only [a,pack,count]
      split at e <;> split <;> omega
    constructor
    · intro k hk
      rw [rank k hk]
      have e := (table_places (u i)).1 k (range k hk) hk
      unfold startRank
      cases eq : u i <;> simp [eq] at e ⊢ <;> omega
    · intro j hj
      obtain ⟨k,_,hk,e⟩ := (table_places (u i)).2 j hj
      refine ⟨k,hk,?_⟩
      rw [rank k hk,e]
      unfold startRank
      split <;> omega
  · intro i b p x hx y hy
    dsimp only [r]
    rw [co.variableRank i x hx,co.variableRank i y hy,← pins i b p]
    exact pack_order l u i x y hx hy

theorem Prepared.local_rank (h : Prepared s l r) (on : s i = some b)
    {x y : Nat} (hx : x < 10) (hy : y < 10) :
    (shifted s r (V i x) < shifted s r (V i y) ↔ row b x < row b y) := by
  unfold shifted row
  rw [twist_v on hx,twist_v on hy]
  exact h.compare i b on _ (rotated b hx) _ (rotated b hy)

theorem Prepared.direction (h : Prepared s l r) (p : s i = some b) (hk : k < 9) :
    if pin b k then shifted s r (V i k) < shifted s r (V i (k+1))
    else shifted s r (V i (k+1)) < shifted s r (V i k) := by
  rw [(templates b).1 _ hk]
  have eq := h.local_rank p (x := k) (y := k+1) (by omega) (by omega)
  have ne := h.new_inj (var_total l i (x := k) (by omega))
    (var_total l i (x := k+1) (by omega)) (by unfold V; omega)
  simp only [decide_eq_true_eq]
  split <;> omega

theorem Prepared.safe (h : Prepared s l r) (p : s i = some b)
    {x y} (hx : x < 9) (hy : y < 9) (ne : x ≠ y) (side : x%2 = y%2) :
    Ports.EvenPair (shifted s r (V i x),shifted s r (V i (x+1)))
      (shifted s r (V i y),shifted s r (V i (y+1))) := by
  have e := (templates b).2 _ hx _ hy ne side
  simp only [Ports.EvenPair,Ports.mix,Ports.parity]
  simp only [Ports.EvenPair,Ports.mix,Ports.parity] at e
  have eq (a c : Nat) (a' : a < 10) (c' : c < 10) :
      decide (shifted s r (V i a) < shifted s r (V i c)) = decide (row b a < row b c) :=
    decide_eq_decide.mpr (h.local_rank p a' c')
  rw [eq x y (by omega) (by omega),eq x (y+1) (by omega) (by omega),
    eq (x+1) y (by omega) (by omega),eq (x+1) (y+1) (by omega) (by omega)]
  exact e

end ThreeRows.Pins
