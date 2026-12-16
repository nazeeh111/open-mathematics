import PinnedDecode
import PinnedSpans

/-! Combining the local orders. A pair of edges not wholly in a
single pinned block has the same four cross comparisons as before.
The tests do not compare two interior stamps of one variable block. -/
namespace ThreeRows.Pins
open Encoding Stamps Transmission Ports

variable {t l : Nat} {s : Setting t} {r : Rank} {f : Formula t l} {x y : Nat}

def InBlock (i : Fin t) (x : Nat) := V i 0 ≤ x ∧ x < V i 9

theorem offset {i : Fin t} (h : InBlock i x) : ∃ k < 9, x = V i k := by
  unfold InBlock V at h
  exact ⟨x-10*i.val,by omega,by unfold V; omega⟩

theorem test_sep (s : Setting t) {k : Nat} (u : tile f k x = .x) (w : tile f k y = .y) :
    ¬ Shared s x y := by
  obtain ⟨a,h,g⟩ := tile_inv f u w
  rintro ⟨j,b,_,xx,yy⟩
  unfold internal V at xx yy
  cases a with
  | var i => change x = 10*i.val+0 at h; omega
  | clause i => change y = 10*t+1+14*i.val+0 at g; omega
  | divider =>
    obtain ⟨v,e⟩ := h
    unfold C Encoding.z at e
    omega
  | occurrence i a =>
    obtain ⟨v,d,_,_,e⟩ := g
    unfold C Encoding.z at e
    omega

theorem preserve_direction (h : Prepared s l r) (old : FeasibleReading (program f) r)
    (hx : x+1 < total t l) :
    if eastward s x then shifted s r x < shifted s r (x+1)
    else shifted s r (x+1) < shifted s r x := by
  by_cases e : ∃ i b, s i = some b ∧ InBlock i x
  · obtain ⟨i,b,p,d⟩ := e
    obtain ⟨k,hk,rfl⟩ := offset d
    rw [pinned p hk]
    exact h.direction p hk
  have stable : eastward s x = east t x := by
    apply order_field
    rintro ⟨i,b,w,d⟩
    exact e ⟨i,b,w,by unfold InBlock; unfold V at *; omega⟩
  have sep : ¬ Shared s x (x+1) := by
    rintro ⟨i,b,p,d,_⟩
    exact e ⟨i,b,p,by simp only [internal,InBlock,V] at *; omega⟩
  have rev : ¬ Shared s (x+1) x := by
    rintro ⟨i,b,p,a,d⟩
    exact sep ⟨i,b,p,d,a⟩
  have g := old.directions x hx
  simp only [program,Program.src,Program.dst] at g
  rw [stable]
  split at g <;> rename_i eq
  · rw [eq,if_pos rfl]
    exact (h.pair (by omega) hx sep).mpr g
  · rw [if_neg eq]
    exact (h.pair hx (by omega) rev).mpr g

theorem preserve_pages (h : Prepared s l r) (old : FeasibleReading (program f) r)
    (hx : x+1 < total t l) (hy : y+1 < total t l) (ne : x ≠ y) (side : x%2 = y%2) :
    EvenPair (shifted s r x,shifted s r (x+1)) (shifted s r y,shifted s r (y+1)) := by
  by_cases e : ∃ i b, s i = some b ∧ InBlock i x ∧ InBlock i y
  · obtain ⟨i,b,p,u,v⟩ := e
    obtain ⟨a,ha,rfl⟩ := offset u
    obtain ⟨c,hc,rfl⟩ := offset v
    exact h.safe p ha hc (by unfold V at *; omega) (by unfold V at *; omega)
  have same (a c : Nat) (aa : x ≤ a ∧ a ≤ x+1) (cc : y ≤ c ∧ c ≤ y+1) :
      decide (shifted s r a < shifted s r c) = decide (r a < r c) := by
    apply decide_eq_decide.mpr
    apply h.pair (by omega) (by omega)
    rintro ⟨i,b,p,u,v⟩
    exact e ⟨i,b,p,by simp only [internal,InBlock,V] at *; omega,
      by simp only [internal,InBlock,V] at *; omega⟩
  simp only [EvenPair,mix,parity]
  rw [same x y (by omega) (by omega),same x (y+1) (by omega) (by omega),
    same (x+1) y (by omega) (by omega),same (x+1) (y+1) (by omega) (by omega)]
  exact old.pages x y hx hy ne side

theorem strip (f : Formula t l) (s : Setting t) :
    Possible f s ↔ ∃ r, FeasibleReading (layout f s) r := by
  refine ⟨fun sat => ?_,fun ⟨_,h⟩ => decode h⟩
  obtain ⟨q,old,ok⟩ := ready f sat
  refine ⟨shifted s q,fun _ _ a d ne => ok.new_inj a d ne,?_,
    fun _ _ => preserve_pages ok old,?_⟩
  · intro i hi
    have z := preserve_direction ok old (x := i) hi
    simp only [layout,redirected,Program.src,Program.dst]
    split at z <;> rename_i d <;> simp [d,z]
  · intro k x y hk hx hy a b
    exact (ok.pair hx hy (test_sep (f := f) (k := k) s a b)).mpr
      (old.tests _ _ _ hk hx hy a b)

end ThreeRows.Pins
