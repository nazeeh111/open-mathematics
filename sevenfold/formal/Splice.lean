import Tours

/-! Delete one complete excursion. To keep both outer and inner nonzero
    conditions, double surviving entries and assign the new position 1. -/
namespace Nets
open Plan
def splice (w : Word) (z : Int) (n : Nat) : Word := fun t =>
  if t < z then 2*w t else if t=z then 1 else 2*w (t+n)

variable {w : Word} {s x h y z : Int} {n k l : Nat} {p r b t : Plan} {q : List Bool}

theorem splice.before (w : Word) (n : Nat) (lt : x<z) :
    splice w z n x = 2*w x := by simp [splice,lt]

theorem splice.after (w : Word) (n : Nat) (lt : z<x) :
    splice w z n x = 2*w (x+n) := by simp [splice,Int.not_lt.mpr (Int.le_of_lt lt),Int.ne_of_gt lt]

theorem splice.both (w : Word) (n : Nat) (le : x≤z) (ge : z≤y)
    (a : w x + w (y+n) ≠ 0) : splice w z n x + splice w z n y ≠ 0 := by
  have h₁ : x=z ∨ x<z := by omega
  have h₂ : z=y ∨ z<y := by omega
  rcases h₁ with rfl|u <;> rcases h₂ with rfl|v
  · simp [splice]
  · rw [splice.after w n v]
    simp only [splice,Int.lt_irrefl,↓reduceIte]; omega
  · rw [splice.before w n u]
    simp only [splice,Int.lt_irrefl,↓reduceIte]; omega
  · rw [splice.before w n u,splice.after w n v]; omega

theorem Fits.transport {w' : Word} {shift : Int} (v : Fits w s p)
    (edge : ∀ a b, s ≤ a → a ≤ b → b ≤ s+p.width → w a + w b ≠ 0 →
      w' (a-shift) + w' (b-shift) ≠ 0)
    (inner : ∀ a, s<a → a<s+p.width → w' (a-shift) = 2*w a) :
    Fits w' (s-shift) p := by
  induction p generalizing s with
  | stop => simp [Fits]
  | visit k b t ib it =>
    rw [Fits] at v ⊢
    rw [Plan.width] at edge inner
    obtain ⟨g,f,e⟩ := v
    obtain ⟨l,mid,eq,pa,ch,can⟩ := g
    refine ⟨⟨by omega,by omega,by omega,?_,?_,?_⟩,?_,?_⟩
    · rw [show s-shift+k+b.width+k = s+k+b.width+k-shift by omega]
      exact edge _ _ (by omega) (by omega) (by omega) pa
    · rw [show s-shift+k = s+k-shift by omega,
          show s+k-shift+b.width = s+k+b.width-shift by omega]
      exact edge _ _ (by omega) (by omega) (by omega) ch
    · intro i pi hi
      rw [show s-shift+i = s+i-shift by omega,
          show s-shift+k+b.width+k-i = s+k+b.width+k-i-shift by omega,
          inner _ (by omega) (by omega), inner _ (by omega) (by omega)]
      have := can i pi (by omega)
      omega
    · rw [show s-shift+k = s+k-shift by omega]
      apply ib f
      · intro a b ha hb hc; exact edge _ _ (by omega) hb (by omega)
      · intro a ha hb; exact inner _ (by omega) (by omega)
    · rw [show s-shift+k+b.width+k = s+k+b.width+k-shift by omega]
      apply it e
      · intro a b ha hb hc; exact edge _ _ (by omega) hb (by omega)
      · intro a ha hb; exact inner _ (by omega) (by omega)

theorem Fits.keepLeft (v : Fits w s p) (n : Nat) (left : s+p.width≤z) :
    Fits (splice w z n) s p := by
  have e : ∀ a b, s≤a → a≤b → b≤s+p.width → w a+w b≠0 →
      splice w z n (a-0)+splice w z n (b-0)≠0 := by
    intro a b h j k l
    simp only [Int.sub_zero]
    by_cases ha : a=z
    · have hb : b=z := by omega
      simp [ha,hb,splice]
    rw [splice.before w n (show a<z by omega)]
    by_cases hb : b=z
    · rw [hb]; simp only [splice,Int.lt_irrefl,↓reduceIte]; omega
    rw [splice.before w n (show b<z by omega)]; omega
  have t := v.transport (shift:=0) e (by
    intro a _ k; rw [Int.sub_zero,splice.before w n (by omega)])
  simpa using t

theorem Fits.keepRight (v : Fits w s p) (n : Nat) (right : z+n≤s) :
    Fits (splice w z n) (s-n) p := by
  apply v.transport
  · intro a b h j k l
    by_cases hb : b-n=z
    · have ha : a-n=z := by omega
      simp [ha,hb,splice]
    rw [splice.after w n (show z<b-n by omega),Int.sub_add_cancel]
    by_cases ha : a-n=z
    · rw [ha]; simp only [splice,Int.lt_irrefl,↓reduceIte]; omega
    rw [splice.after w n (show z<a-n by omega),Int.sub_add_cancel]; omega
  · intro a ha hh
    rw [splice.after w n (by omega),Int.sub_add_cancel]

end Nets
