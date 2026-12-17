import AxisChange
import BarBound
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A grid certificate is a finite collection of separated boxes. The count
test uses area. Empty grids are harmless and can be omitted. -/
namespace PalletLoading.Grids
open Finset Lines

variable {W H U V a b m k n v w : ℕ}

def Within (W H : ℕ) (p : Box) : Prop := p.x + p.w ≤ W ∧ p.y + p.h ≤ H

def Apart (p q : Box) : Prop :=
  p.x+p.w ≤ q.x ∨ q.x+q.w ≤ p.x ∨ p.y+p.h ≤ q.y ∨ q.y+q.h ≤ p.y

def Aligned (a b : ℕ) (p : Box) : Prop :=
  (a ∣ p.w ∧ b ∣ p.h) ∨ (b ∣ p.w ∧ a ∣ p.h)

/-- At most k rectangular grids, with total covered area at least v. -/
def Cert (W H a b k v : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → Box),
    Fintype.card I ≤ k ∧ (∀ i, Aligned a b (p i)) ∧ (∀ i, Within W H (p i)) ∧
    (∀ i j, i ≠ j → Apart (p i) (p j)) ∧ v ≤ ∑ i, (p i).w * (p i).h

theorem Cert.weaken (c : Cert W H a b k v)
    (wk : k ≤ m) (wa : w ≤ v) : Cert W H a b m w := by
  obtain ⟨I,t,p,l,d,f,s,h⟩ := c
  exact ⟨I,t,p,l.trans wk,d,f,s,wa.trans h⟩

theorem Cert.enlarge (c : Cert W H a b k v)
    (wx : W ≤ U) (hy : H ≤ V) : Cert U V a b k v := by
  obtain ⟨I,t,p,l,d,f,s,h⟩ := c
  exact ⟨I,t,p,l,d,fun i => ⟨(f i).1.trans wx,(f i).2.trans hy⟩,s,h⟩

theorem one (p : Box) (d : Aligned a b p) (f : Within W H p) :
    Cert W H a b 1 (p.w*p.h) := by
  exact ⟨Unit,inferInstance,fun _ => p,by simp,fun _ => d,fun _ => f,
    fun i j ne => (ne (Subsingleton.elim i j)).elim,by simp⟩

def turn (p : Box) : Box := ⟨p.y,p.x,p.h,p.w⟩

theorem Cert.turn (c : Cert W H a b k v) : Cert H W a b k v := by
  obtain ⟨I,t,p,l,d,f,s,h⟩ := c
  refine ⟨I,t,fun i => Grids.turn (p i),l,?_,fun i => ⟨(f i).2,(f i).1⟩,?_,?_⟩
  · intro i
    rcases d i with ⟨u,z⟩|⟨u,z⟩
    · exact Or.inr ⟨z,u⟩
    · exact Or.inl ⟨z,u⟩
  · intro i j ne
    have hij := s i j ne
    simp only [Apart,Grids.turn] at hij ⊢
    omega
  · simpa only [Grids.turn,Nat.mul_comm] using h

theorem Cert.next (c : Cert W H a b k v) (e : Cert U H a b m w) :
    Cert (W+U) H a b (k+m) (v+w) := by
  obtain ⟨I,t,p,l,d,f,s,h⟩ := c
  obtain ⟨J,r,q,u,o,g,z,y⟩ := e
  let shifted (j : J) : Box := ⟨W+(q j).x,(q j).y,(q j).w,(q j).h⟩
  refine ⟨I ⊕ J,inferInstance,Sum.elim p shifted,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add l u
  · rintro (i|j)
    · exact d i
    · exact o j
  · rintro (i|j)
    · exact ⟨(f i).1.trans (Nat.le_add_right _ _),(f i).2⟩
    · have := (g j).1
      exact ⟨by simp only [Sum.elim_inr,shifted]; omega,(g j).2⟩
  · rintro (i|i) (j|j) ne
    · exact s i j (fun h => ne (congrArg Sum.inl h))
    · exact Or.inl ((f i).1.trans (Nat.le_add_right _ _))
    · exact Or.inr (Or.inl ((f j).1.trans (Nat.le_add_right _ _)))
    · have := z i j (fun h => ne (congrArg Sum.inr h))
      simp only [Apart,Sum.elim_inr,shifted] at *
      omega
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add h y

theorem Cert.above (c : Cert W H a b k v) (e : Cert W V a b m w) :
    Cert W (H+V) a b (k+m) (v+w) := (c.turn.next e.turn).turn

private theorem cell_bounds (x a i n : ℕ) (hi : i < n) :
    x ≤ x+i*a ∧ x+i*a+a ≤ x+n*a := by
  have := Nat.mul_le_mul_right a hi
  rw [Nat.succ_mul] at this
  omega

private theorem in_line {i j : ℕ} (x w : ℕ) (h : i < j) : x+i*w+w ≤ x+j*w :=
  (cell_bounds _ _ i j h).2

/-- Subdivide each grid and retain just the requested number of tiles. -/
theorem Cert.sound (c : Cert W H a b k (n*(a*b))) (ha : 0<a) (hb : 0<b) :
    RealPacks W H a b n := by
  classical
  obtain ⟨I,t,p,_,d,f,s,h⟩ := c
  have dims : ∀ i, ∃ u v C R : ℕ,
      ((u=a ∧ v=b) ∨ (u=b ∧ v=a)) ∧ (p i).w=C*u ∧ (p i).h=R*v := by
    intro i
    rcases d i with ⟨⟨C,e⟩,⟨R,r⟩⟩|⟨⟨C,e⟩,⟨R,r⟩⟩
    · exact ⟨a,b,C,R,Or.inl ⟨rfl,rfl⟩,e.trans (mul_comm _ _),r.trans (mul_comm _ _)⟩
    · exact ⟨b,a,C,R,Or.inr ⟨rfl,rfl⟩,e.trans (mul_comm _ _),r.trans (mul_comm _ _)⟩
  choose u v C R hd using dims
  let J := Σ i : I, Fin (C i) × Fin (R i)
  have hj : n ≤ Fintype.card J := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ha hb)
    simp only [J,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,sum_mul]
    apply h.trans
    refine sum_le_sum fun i _ => ?_
    rw [(hd i).2.1,(hd i).2.2]
    rcases (hd i).1 with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv] <;> exact le_of_eq (by ring)
  let mapJ (i : Fin n) : J := (Fintype.equivFin J).symm (Fin.castLE hj i)
  have inject : Function.Injective mapJ := (Fintype.equivFin J).symm.injective.comp
    (Fin.castLE_injective hj)
  let x (i : J) := (p i.1).x+i.2.1.val*u i.1
  let y (i : J) := (p i.1).y+i.2.2.val*v i.1
  have inx (i : J) : (p i.1).x ≤ x i ∧ x i+u i.1 ≤ (p i.1).x+(p i.1).w := by
    rw [(hd i.1).2.1]
    exact cell_bounds _ _ _ _ i.2.1.isLt
  have iny (i : J) : (p i.1).y ≤ y i ∧ y i+v i.1 ≤ (p i.1).y+(p i.1).h := by
    rw [(hd i.1).2.2]
    exact cell_bounds _ _ _ _ i.2.2.isLt
  apply real_iff_nat.mpr
  refine ⟨fun i => u (mapJ i).1, fun i => v (mapJ i).1, fun i => x (mapJ i),
    fun i => y (mapJ i),fun i => (hd _).1,?_,?_⟩
  · intro i
    exact ⟨(inx _).2.trans (f _).1,(iny _).2.trans (f _).2⟩
  · suffices sep : ∀ i j : J, i ≠ j → x i+u i.1 ≤ x j ∨ x j+u j.1 ≤ x i ∨
        y i+v i.1 ≤ y j ∨ y j+v j.1 ≤ y i from
      fun i j ne => sep _ _ (fun e => ne (inject e))
    rintro ⟨i,c₁,r₁⟩ ⟨j,c₂,r₂⟩ ne
    by_cases hi : i=j
    · subst j
      rcases lt_trichotomy c₁.val c₂.val with lt|eq|gt
      · exact Or.inl (in_line _ _ lt)
      · have hc := Fin.ext eq
        subst c₂
        rcases lt_trichotomy r₁.val r₂.val with lt|eq|gt
        · exact Or.inr (Or.inr (Or.inl (in_line _ _ lt)))
        · have hr := Fin.ext eq
          subst r₂
          exact (ne rfl).elim
        · exact Or.inr (Or.inr (Or.inr (in_line _ _ gt)))
      · exact Or.inr (Or.inl (in_line _ _ gt))
    · have pair := s i j hi
      have xi := inx ⟨i,c₁,r₁⟩
      have xj := inx ⟨j,c₂,r₂⟩
      have yi := iny ⟨i,c₁,r₁⟩
      have yj := iny ⟨j,c₂,r₂⟩
      simp only [Apart] at pair
      dsimp only at xi xj yi yj ⊢
      omega

#print axioms Cert.sound

end PalletLoading.Grids
