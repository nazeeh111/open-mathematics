import CentralBoard

/-! Turn and scale the 26-grid certificate back to the original walls.
Normalizing by a common factor allows either wall to have leftover length. -/
namespace PalletLoading.Central
open Lines Grids Finset

variable {W H A B u v a c g n r : ℕ}

def stretch (g : ℕ) (p : Box) : Box := ⟨g*p.x,g*p.y,g*p.w,g*p.h⟩

theorem scale (layout : Cert W H a c r (n*(a*c))) (g : ℕ) :
    Cert (g*W) (g*H) (g*a) (g*c) r (n*((g*a)*(g*c))) := by
  obtain ⟨I,t,p,k,d,f,s,h⟩ := layout
  refine ⟨I,t,fun i => stretch g (p i),k,?_,?_,?_,?_⟩
  · intro i
    rcases d i with ⟨l,z⟩|⟨l,z⟩
    · exact Or.inl ⟨Nat.mul_dvd_mul_left g l,Nat.mul_dvd_mul_left g z⟩
    · exact Or.inr ⟨Nat.mul_dvd_mul_left g l,Nat.mul_dvd_mul_left g z⟩
  · intro i
    simp only [Within,stretch,← Nat.mul_add]
    exact ⟨Nat.mul_le_mul_left _ (f i).1,Nat.mul_le_mul_left _ (f i).2⟩
  · intro i j ne
    simp only [Apart,stretch,← Nat.mul_add]
    rcases s i j ne with z|z|z|z
    · exact Or.inl (Nat.mul_le_mul_left _ z)
    · exact Or.inr (Or.inl (Nat.mul_le_mul_left _ z))
    · exact Or.inr (Or.inr (Or.inl (Nat.mul_le_mul_left _ z)))
    · exact Or.inr (Or.inr (Or.inr (Nat.mul_le_mul_left _ z)))
  · calc
      _ = g*g*(n*(a*c)) := by ring
      _ ≤ g*g*∑ i,(p i).w*(p i).h := Nat.mul_le_mul_left _ h
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by simp only [stretch]; ring)

theorem swap (layout : Cert W H a c r (n*(a*c))) :
    Cert W H c a r (n*(c*a)) := by
  obtain ⟨I,t,p,k,d,f,s,h⟩ := layout
  rw [Nat.mul_comm c a]
  exact ⟨I,t,p,k,fun i => Or.symm (d i),f,s,h⟩

theorem restore (layout : Cert W H a c r (n*(a*c)))
    (walls : (A/g=W ∧ B/g=H) ∨ (A/g=H ∧ B/g=W))
    (sides : (u=g*a ∧ v=g*c) ∨ (u=g*c ∧ v=g*a)) :
    Cert A B u v r (n*(u*v)) := by
  have q : Cert (A/g) (B/g) a c r (n*(a*c)) := by
    rcases walls with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y]
      exact layout
    · rw [x,y]
      exact layout.turn
  have t := (scale q g).enlarge (Nat.mul_div_le A g) (Nat.mul_div_le B g)
  rcases sides with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y]
    exact t
  · rw [x,y]
    exact swap t

def Matches (A B u v d Q : ℕ) :=
  let g := u.gcd v
  ((A/g=wall d Q ∧ B/g=roof d) ∨ (A/g=roof d ∧ B/g=wall d Q)) ∧
  ((u/g=19 ∧ v/g=side d) ∨ (u/g=side d ∧ v/g=19))

/-- Every affirmative requested count up to the arithmetic threshold,
including swapped tile sides, transposed walls and common scaling. -/
theorem accepted {d Q : ℕ} (h : Case d Q) (hu : 0<u) (hv : 0<v)
    (matchBoard : Matches A B u v d Q) (want : n≤allowance d Q) :
    Cert A B u v 26 (n*(u*v)) ∧ RealPacks A B u v n := by
  have su := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have sv := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  let g := u.gcd v
  have dim : (u=g*19 ∧ v=g*side d) ∨ (u=g*side d ∧ v=g*19) := by
    rcases matchBoard.2 with ⟨m,k⟩|⟨m,k⟩
    · rw [m] at su
      rw [k] at sv
      exact Or.inl ⟨su.symm,sv.symm⟩
    · rw [m] at su
      rw [k] at sv
      exact Or.inr ⟨su.symm,sv.symm⟩
  rw [h.matches] at want
  have lean := h.grids.weaken le_rfl (Nat.mul_le_mul_right _ want)
  have actual := restore lean matchBoard.1 dim
  exact ⟨actual,actual.sound hu hv⟩

theorem swapped :
    RealPacks 411563 2860598462502 27438 19 2258328796832 :=
  (accepted (d:=1444) (Q:=104256814) (A:=411563) (B:=2860598462502)
    (u:=27438) (v:=19) (n:=2258328796832) ⟨by decide,by decide,by decide⟩
    (by decide) (by decide) (by unfold Matches; decide) (by decide)).2

#print axioms scale
#print axioms restore
#print axioms accepted
#print axioms swapped
end PalletLoading.Central
