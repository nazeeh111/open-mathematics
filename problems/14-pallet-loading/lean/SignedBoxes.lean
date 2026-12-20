import SignedGeometry

/-! Pack directly with signed changes of the two coordinates.
Nonnegativity is required on whole intervals of tiles and on vacant cells. -/
namespace PalletLoading.Signed
open Finset Lines Grids

variable {n W H a b L M c : ℕ} {Z : Fin n → Box} {f g : ℕ → ℤ}

def mapped (f g : ℕ → ℤ) (p : Box) : Box :=
  if f p.x < f (p.x+p.w) ∧ g p.y < g (p.y+p.h) then
    ⟨(f p.x).toNat,(g p.y).toNat,(change f p.x p.w).toNat,(change g p.y p.h).toNat⟩
  else ⟨0,0,0,0⟩

theorem size (p : Box) (dir : directed f g p) :
    ((mapped f g p).w : ℤ) * (mapped f g p).h =
    change f p.x p.w * change g p.y p.h := by
  unfold directed at dir
  simp only [mapped]
  split
  · simp only [Int.toNat_of_nonneg dir.1,Int.toNat_of_nonneg dir.2]
  · unfold change at dir ⊢
    rcases (show f (p.x+p.w) = f p.x ∨ g (p.y+p.h) = g p.y by omega) with e|e <;> simp [e]

def Safe (a b c : ℕ) (f : ℕ → ℤ) : Prop :=
  f 0 = 0 ∧ (∀ x, change f x b = c) ∧
    ∀ x, 0 ≤ change f x a ∧ a ∣ (change f x a).toNat

private theorem bounds (ok : Good Z W H a b) (u : Safe a b c f) (v : Safe a b c g)
    (e : f W=L) (j : g H=M)
    (clean : ∀ z ∈ missing Z W H, 0 ≤ jump f z.1 ∧ 0 ≤ jump g z.2)
    (dir : ∀ k, directed f g (Z k)) (k : Fin n)
    (p : f (Z k).x < f ((Z k).x+(Z k).w) ∧ g (Z k).y < g ((Z k).y+(Z k).h)) :
    0 ≤ f (Z k).x ∧ f ((Z k).x+(Z k).w) ≤ L ∧
    0 ≤ g (Z k).y ∧ g ((Z k).y+(Z k).h) ≤ M := by
  have lo := walls ok (by rw [u.1,e]; omega) clean dir (k:=k) (i:=f (Z k).x) (j:=g (Z k).y)
    ⟨le_rfl,p.1,le_rfl,p.2⟩
  have hi := walls ok (by rw [u.1,e]; omega) clean dir (k:=k) (i:=f ((Z k).x+(Z k).w)-1)
    (j:=g ((Z k).y+(Z k).h)-1) (by unfold inside; omega)
  simp only [inside,board,zero_add,u.1,v.1,e,j] at lo hi
  omega

theorem certificate (ok : Good Z W H a b) (u : Safe a b c f) (v : Safe a b c g)
    (e : f W=L) (j : g H=M)
    (vac : ∀ z ∈ missing Z W H, jump f z.1=1 ∧ jump g z.2=1) :
    Cert L M a c n (L*M-(missing Z W H).card) := by
  have clean (z) (hz : z ∈ missing Z W H) : 0 ≤ jump f z.1 ∧ 0 ≤ jump g z.2 :=
    ⟨by rw [(vac _ hz).1]; decide,by rw [(vac _ hz).2]; decide⟩
  have dir (k) : directed f g (Z k) := by
    unfold directed
    rcases ok.dir k with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q,v.2.1]
      exact ⟨(u.2.2 _).1,by omega⟩
    · rw [p,q,u.2.1]
      exact ⟨by omega,(v.2.2 _).1⟩
  have bd := bounds ok u v e j clean dir
  refine ⟨Fin n,inferInstance,fun k => mapped f g (Z k),by simp,?_,?_,?_,?_⟩
  · intro k
    simp only [mapped]
    split
    · rcases ok.dir k with ⟨p,q⟩|⟨p,q⟩
      · left
        simp only [p,q,v.2.1,Int.toNat_natCast]
        exact ⟨(u.2.2 _).2,dvd_refl _⟩
      · right
        simp only [p,q,u.2.1,Int.toNat_natCast]
        exact ⟨dvd_refl _,(v.2.2 _).2⟩
    · simp [Aligned]
  · intro k
    simp only [mapped]
    split
    · rename_i h
      have l := bd k h
      simp only [Within,change]
      omega
    · simp [Within]
  · intro k r ne
    simp only [mapped]
    split
    · rename_i hk
      split
      · rename_i hr
        have l := bd k hk
        have d := bd r hr
        by_contra bad
        simp only [Apart,change] at bad
        exact unique ok clean dir ne
          (i:=max (f (Z k).x) (f (Z r).x)) (j:=max (g (Z k).y) (g (Z r).y))
          (by unfold inside; omega) (by unfold inside; omega)
      · simp [Apart]
    · simp [Apart]
  · have eq := balance ok f g
    have m : (∑ z ∈ missing Z W H, test f g z) = (missing Z W H).card := by
      calc
        _ = ∑ _z ∈ missing Z W H, (1:ℤ) :=
          sum_congr rfl fun z hz => by simp [test,(vac z hz).1,(vac z hz).2]
        _ = _ := by simp
    rw [m] at eq
    have s : ((∑ k, (mapped f g (Z k)).w * (mapped f g (Z k)).h : ℕ) : ℤ) =
        ∑ k, change f (Z k).x (Z k).w * change g (Z k).y (Z k).h := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun k _ => by rw [Nat.cast_mul]; exact size _ (dir k)
    rw [←s] at eq
    have u0 : change f 0 W = L := by simp [change,e,u.1]
    have v0 : change g 0 H = M := by simp [change,j,v.1]
    rw [u0,v0,← Nat.cast_mul,← Nat.cast_add] at eq
    have exactArea := (Nat.cast_inj (R:=ℤ)).mp eq
    apply Nat.sub_le_iff_le_add.mpr
    rw [← exactArea,add_comm]

#print axioms certificate
end PalletLoading.Signed
