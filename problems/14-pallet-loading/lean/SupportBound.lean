import SupportAxes
import FrameRegions

/-! The same orientation counts must satisfy all changes of lengths.
After choosing a common unit, each transformed tile with at least one
side divisible by m can be subdivided into bars of size 1 by m. This
reduces the modular area estimate to the one for identical bars. -/

namespace PalletLoading.Support
open Finset AxisChange Lines Grids

variable {W H A B a b n k l u v r s m : ℕ} {o : Fin n → Bool}

/-- The number of tiles with a particular orientation label. -/
def count (o : Fin n → Bool) (t : Bool) : ℕ := ∑ i, if o i = t then 1 else 0

theorem split (o : Fin n → Bool) : count o false + count o true = n := by
  unfold count
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := by
      refine sum_congr rfl ?_
      intro i _
      cases e : o i <;> simp [e]
    _ = n := by simp

private theorem covered (o : Fin n → Bool) (u v r s : ℕ) :
    count o false * (v*r) + count o true * (u*s) =
      ∑ i, size u v (o i) * size s r (o i) := by
  unfold count
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  cases e : o i <;> simp [e,size]

private theorem multiple (h : m∣v ∨ m∣r) : m∣v*r := by
  rcases h with h|h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right h _

/-- Each of the two transformed shapes may use either side for the
divisibility test. Neither positive widths nor positive heights are needed
here. Zero dimensions will give orientation bounds. -/
theorem modular (hm : 0<m) (hf : m∣v ∨ m∣r) (ht : m∣u ∨ m∣s)
    (pack : Oriented A B u v s r o) :
    count o false * (v*r) + count o true * (u*s) + bar A B m ≤ A*B := by
  have divides : m ∣ count o false * (v*r) + count o true * (u*s) :=
    dvd_add (dvd_mul_of_dvd_right (multiple hf) _) (dvd_mul_of_dvd_right (multiple ht) _)
  obtain ⟨z,hz⟩ := divides
  have area : z*(1*m) = count o false * (v*r) + count o true * (u*s) := by
    rw [one_mul,mul_comm z,hz]
  obtain ⟨x,y,fit,sep⟩ := pack
  let p (i : Fin n) : Box := ⟨x i,y i,size u v (o i),size s r (o i)⟩
  have cert : Cert A B 1 m n (z*(1*m)) := by
    refine ⟨Fin n,inferInstance,p,by simp,?_,fit,sep,?_⟩
    · intro i
      cases e : o i
      · simpa [Aligned,p,size,e] using hf.symm
      · simpa [Aligned,p,size,e] using ht.symm
    · exact (area.trans (covered o u v r s)).le
  have h := Regions.upper (cert.sound (by decide) hm) hm
  rw [area] at h
  exact h

/-- Here k counts the b by a tiles and l counts the a by b tiles.
The same two numbers work for all certified changes, even if the
long and short lengths are scaled differently on the two axes. -/
def Compatible (W H a b k l : ℕ) : Prop :=
  ∀ A B u v r s m, 0<m → FitsInto W a b A u v → FitsInto H a b B r s →
    (m∣v ∨ m∣r) → (m∣u ∨ m∣s) →
    k*(v*r) + l*(u*s) + bar A B m ≤ A*B

theorem compatible (ha : 0<a) (hb : 0<b) (pack : RealPacks W H a b n) :
    ∃ o : Fin n → Bool, Oriented W H a b b a o ∧
      Compatible W H a b (count o false) (count o true) := by
  obtain ⟨o,p,all⟩ := simultaneous ha hb pack
  exact ⟨o,p,fun A B u v r s _ hm w h hf ht =>
    modular hm hf ht (all A B u v r s w h)⟩

private theorem keep (W a : ℕ) (hb : 0<b) : FitsInto W a b (W/b) 0 1 := by
  intro i j f
  rw [mul_zero,mul_one,zero_add]
  exact (Nat.le_div_iff_mul_le hb).mpr (by omega)

theorem Compatible.caps (p : Compatible W H a b k l) (ha : 0<a) (hb : 0<b) :
    k ≤ W/b * (H/a) ∧ l ≤ W/a * (H/b) := by
  have h := p _ _ _ _ _ _ 1 (by decide) (keep W a hb) (exchange (keep H b ha))
    (Or.inl (one_dvd _)) (Or.inl (one_dvd _))
  have g := p _ _ _ _ _ _ 1 (by decide) (exchange (keep W b ha)) (keep H a hb)
    (Or.inl (one_dvd _)) (Or.inl (one_dvd _))
  simp only [mul_one,mul_zero,zero_add,add_zero] at h g
  omega

/-- All modular area tests with independently minimal supporting walls. -/
theorem Compatible.walls (p : Compatible W H a b k l) (ha : 0<a) (hb : 0<b)
    (hm : 0<m) (hf : m∣v ∨ m∣r) (ht : m∣u ∨ m∣s) :
    k*(v*r) + l*(u*s) + bar (liftAt a b u v W) (liftAt a b r s H) m ≤
      liftAt a b u v W * liftAt a b r s H :=
  p _ _ _ _ _ _ m hm ((wall_iff ha hb).mpr le_rfl) ((wall_iff ha hb).mpr le_rfl) hf ht

/-- Clear denominators by m. The two normalized ratios are z/m and
w/m, with common length a sent to the unit on both axes. The second
inequality exchanges a and b while keeping the orientation counts. -/
theorem supports (ha : 0<a) (hb : 0<b) (pack : RealPacks W H a b n) :
    ∃ k l : ℕ, k+l=n ∧ k≤W/b*(H/a) ∧ l≤W/a*(H/b) ∧
      ∀ m z w : ℕ, 0<m →
        k*(z*m) + l*(m*w) + bar (liftAt a b m z W) (liftAt a b m w H) m ≤
          liftAt a b m z W * liftAt a b m w H ∧
        k*(m*w) + l*(z*m) + bar (liftAt a b z m W) (liftAt a b w m H) m ≤
          liftAt a b z m W * liftAt a b w m H := by
  obtain ⟨o,_,p⟩ := compatible ha hb pack
  obtain ⟨x,y⟩ := p.caps ha hb
  refine ⟨_,_,split o,x,y,?_⟩
  intro m z w hm
  exact ⟨p.walls ha hb hm (Or.inr dvd_rfl) (Or.inl dvd_rfl),
    p.walls ha hb hm (Or.inl dvd_rfl) (Or.inr dvd_rfl)⟩

/-- Sending the side b to the same rational ratio in both directions
removes the unknown orientation counts. -/
theorem common (ha : 0<a) (hb : 0<b) (pack : RealPacks W H a b n)
    (hm : 0<m) (z : ℕ) :
    n*(z*m) + bar (liftAt a b m z W) (liftAt a b m z H) m ≤
      liftAt a b m z W * liftAt a b m z H := by
  obtain ⟨k,l,e,_,_,p⟩ := supports ha hb pack
  have h := (p m z z hm).1
  rw [mul_comm m z,← add_mul,e] at h
  exact h

#print axioms split
#print axioms modular
#print axioms compatible
#print axioms Compatible.caps
#print axioms Compatible.walls
#print axioms supports
#print axioms common
end PalletLoading.Support
