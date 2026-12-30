import WordSound
import ExteriorReader
import MorganTunnels

/-! Sufficiency of opening the doubled word and necessity of local parity. -/
namespace Morgan.Packed
open Comb ThreeRows.Bounded.Bits ThreeRows.Rectangles

def Parsed (v : Strip) := ∃ k, Anchor v k ∧ DiskWords.Opened (DiskWords.contour (layout v k))

theorem initial_write (x : Data) {C : Nat → Prop} {k : Nat} (h : Anchor x.v k)
    (len : x.length = 3*x.v.n-2) (ok : ∀ i, i+1 < x.v.n → C (i+1))
    (main : C (addr x.v.n k 0 (width x.v.n) (width x.v.n))) :
    Rows (UpTo x.v.n C) (x.req 0 k) := by
  rw [root_query]
  constructor
  · simp only [initial,times,less_iff,same_iff,x.dir_eq k h.index,x.glyph_eq k h.index,
      h.starts,h.reflex,Bool.toNat_true]
    have b := h.index
    unfold Strip.period at b
    exact ⟨⟨⟨⟨h.pos,len⟩,by omega⟩,trivial⟩,trivial⟩
  intro j l _
  change br (less 0 j * less j x.v.n) 1 _ = 1 at l
  by_cases e : 0 < j ∧ j < x.v.n
  · have eq : j-1+1 = j := by omega
    simpa only [eq] using ok (j-1) (by omega)
  have z : less 0 j * less j x.v.n = 0 := by
    simp only [less]
    split <;> split <;> simp_all
  rw [z,br,if_pos rfl,same_iff] at l
  exact l.symm ▸ main

theorem bound_choice {n k : Nat} (a : k < 2*n) : k < 7*base n*base n := by
  have t : k < 7*base n := by unfold base width; omega
  exact Nat.lt_of_lt_of_le t (Nat.le_mul_of_pos_right _ (by unfold base; omega))

/-- A finite derivation of the full interval and the input checks
suffice for acceptance by the polynomially clocked machine. -/
theorem of_full_interval {w : Word} {k : Nat} (len : w.size = 3*columns w-2)
    (ok : ∀ i, i+1 < columns w → vertex w i = 1) (h : Anchor (strip w) k)
    (e : Free (layout (strip w) k) 0 (width (columns w)) 0) : Boundary.marked w := by
  have hk := h.index
  rw [strip_len] at hk
  have n := h.pos
  change 0 < columns w at n
  have mx : 0 < 7*base (columns w)*base (columns w) := bound_choice (by omega)
  have wr : Writer (layout (strip w) k) (Proof w) (columns w) k :=
    make_writer (x := data w) h (fun _ _ i u r => prove i u r)
  refine (root w).mpr (prove (G.pos w) (bound_choice hk) (initial_write (data w) h len ?_ ?_))
  · intro i hi
    change i+1 < columns w at hi
    have le : columns w ≤ last (columns w) := by unfold last addr; exact Nat.le_add_right _ _
    apply prove (a := 0) (by rw [G_size]; omega) mx
    change Rows _ ((data w).req (i+1) 0)
    rw [check_query (data w) _ _ (Nat.zero_lt_succ _) hi,row_blank]
    exact ok i hi
  exact wr.zero e

theorem recognize {w : Word} (len : w.size = 3*columns w-2)
    (ok : ∀ i, i+1 < columns w → vertex w i = 1) (p : Parsed (strip w)) :
    Boundary.marked w := by
  obtain ⟨k,h,d⟩ := p
  have free := d.read (turns h) rfl
  rw [size_eq] at free
  exact of_full_interval len ok h free

private theorem odd (a b x z : Nat) (p : Bool)
    (ha : a ≤ 1) (hb : b ≤ 1) (hx : x ≤ 1) (hz : z ≤ 1)
    (loc : (arrow p a = arrow (!p) b) ≠ (arrow p x = arrow (!p) z)) :
    same ((x+z+a+b)%2) 1 = 1 := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;>
    cases p <;> simp [arrow,same] at *

theorem local_checks {w : Word} (len : w.size = 3*columns w-2) (f : Foldable (sheet w))
    (i : Nat) (hi : i+1 < columns w) : vertex w i = 1 := by
  obtain ⟨r,h⟩ := f
  have u := Tunnels.adjacent h rfl i hi
  rw [top_bit len hi,bottom_bit len hi,seam_bit len hi,seam_bit len (by omega),even_next] at u
  apply odd _ _ _ _ (evenCol i) (binary w _) (binary w _) (binary w _) (binary w _)
  intro e
  rcases u with ⟨a,b,_⟩|⟨a,b,_⟩
  · exact a (e.mpr b)
  · exact b (e.mp a)

end Morgan.Packed
