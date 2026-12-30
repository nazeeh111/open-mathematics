import Tours

/-! The support of the turn word locks all the passage ends to one lattice.
This argument only uses addition, subtraction and endpoint mismatches. -/
namespace Nets
open Plan

structure Subgroup (G : Int → Prop) : Prop where
  zero : G 0
  add : ∀ {x y}, G x → G y → G (x+y)
  sub : ∀ {x y}, G x → G y → G (x-y)

def Placed (G : Int → Prop) (s : Int) : Plan → Prop
  | stop => True
  | visit k b t =>
    G s ∧ G k ∧ G (s+k) ∧ G (s+k+b.width) ∧ G (s+k+b.width+k) ∧
    Placed G (s+k) b ∧ Placed G (s+k+b.width+k) t
termination_by t => t

variable {w : Word} {s : Int} {p : Plan} {G : Int → Prop}

theorem mismatch {x y : Int} (hw : ∀ i, w i ≠ 0 → G i)
    (h : w x + w y ≠ 0) : G x ∨ G y := by
  by_cases ex : w x = 0
  · exact Or.inr (hw y (by intro ey; rw [ex,ey] at h; exact h rfl))
  · exact Or.inl (hw x ex)

/-- In particular, if all turns are supported on the multiples of h,
every compressed passage has length a multiple of h. -/
theorem on_support (C : Subgroup G) (hw : ∀ i, w i ≠ 0 → G i)
    (h : Fits w s p) : G p.width ∧ Placed G s p := by
  induction p generalizing s with
  | stop => exact ⟨C.zero,by simp [Placed]⟩
  | visit k b t ih jt =>
    rw [Fits] at h
    obtain ⟨e,f,g⟩ := h
    obtain ⟨w₁,b₁⟩ := ih f
    obtain ⟨w₂,t₂⟩ := jt g
    have a : G (s+k) := by
      rcases mismatch hw e.child with h|h
      · exact h
      · simpa only [Int.add_sub_cancel] using C.sub h w₁
    have b' := C.add a w₁
    have l : G k := by
      rcases mismatch hw e.parent with h|h
      · simpa only [show s+↑k-s=(k : Int) by omega] using C.sub a h
      · simpa only [show s+↑k+↑b.width+↑k-(s+↑k+↑b.width)=(k : Int) by omega] using C.sub h b'
    have start : G s := by simpa only [Int.add_sub_cancel] using C.sub a l
    constructor
    · simp only [Plan.width,Int.natCast_add]
      exact C.add (C.add (C.add l w₁) l) w₂
    · rw [Placed]
      exact ⟨start,l,a,b',C.add b' l,b₁,t₂⟩

theorem lattice_support (m : Int) (hw : ∀ i, w i ≠ 0 → m ∣ i)
    (h : Fits w s p) :
    m ∣ (p.width : Int) ∧ Placed (fun i => m ∣ i) s p :=
  on_support (G:=fun i => m ∣ i)
    ⟨Int.dvd_zero _,fun hx hy => Int.dvd_add hx hy,
      fun hx hy => Int.dvd_sub hx hy⟩ hw h

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

/-- The only way a positive sum of two integer squares can divide 3401
is for one coordinate to vanish. No primitivity condition is needed. -/
theorem no_slant {p q : Nat}
    (f : p*p+q*q ∣ 3401) : p=0 ∨ q=0 := by
  have small : ∀ (a b : Fin 59),
      a.val*a.val+b.val*b.val ∣ 3401 → a.val=0 ∨ b.val=0 := by decide +kernel
  have v := Nat.le_of_dvd (by decide : 0<3401) f
  have a : p<59 := by
    apply Nat.lt_of_not_ge
    intro k
    have t : 59*59≤p*p := Nat.mul_le_mul k k
    omega
  have b : q<59 := by
    apply Nat.lt_of_not_ge
    intro k
    have t : 59*59≤q*q := Nat.mul_le_mul k k
    omega
  exact small ⟨p,a⟩ ⟨q,b⟩ f

#print axioms lattice_support
#print axioms no_slant
end Nets
