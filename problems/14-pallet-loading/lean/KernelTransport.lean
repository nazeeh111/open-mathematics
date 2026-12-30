import SignedBoxes

/-! Transport any real placement by signed coordinate changes. Each
whole tile interval must have nonnegative image length divisible by
its replacement side. Unit vacancy intervals must retain length one.
The proof uses the pointwise crossing count from SignedGeometry. -/

namespace PalletLoading.Waste
open Finset Lines Grids Signed

variable {n W H a b L M c d t K : ℕ} {Z : Fin n → Box} {f g : ℕ → ℤ}

structure Safe (a b c d : ℕ) (f : ℕ → ℤ) : Prop where
  zero : f 0=0
  first : ∀ x, 0≤change f x a ∧ c∣(change f x a).toNat
  second : ∀ x, 0≤change f x b ∧ d∣(change f x b).toNat

private theorem bounds (ok : Good Z W H a b) (u : Safe a b c d f) (v : Safe a b c d g)
    (e : f W=L) (j : g H=M)
    (clean : ∀ z ∈ missing Z W H, 0 ≤ jump f z.1 ∧ 0 ≤ jump g z.2)
    (dir : ∀ k, directed f g (Z k)) (k : Fin n)
    (p : f (Z k).x < f ((Z k).x+(Z k).w) ∧ g (Z k).y < g ((Z k).y+(Z k).h)) :
    0 ≤ f (Z k).x ∧ f ((Z k).x+(Z k).w) ≤ L ∧
    0 ≤ g (Z k).y ∧ g ((Z k).y+(Z k).h) ≤ M := by
  have lo := walls ok (by rw [u.zero,e]; omega) clean dir (k:=k) (i:=f (Z k).x) (j:=g (Z k).y)
    ⟨le_rfl,p.1,le_rfl,p.2⟩
  have hi := walls ok (by rw [u.zero,e]; omega) clean dir (k:=k) (i:=f ((Z k).x+(Z k).w)-1)
    (j:=g ((Z k).y+(Z k).h)-1) (by unfold inside; omega)
  simp only [inside,board,zero_add,u.zero,v.zero,e,j] at lo hi
  omega

theorem certificate (ok : Good Z W H a b) (u : Safe a b c d f) (v : Safe a b c d g)
    (e : f W=L) (j : g H=M)
    (vac : ∀ z ∈ missing Z W H, jump f z.1=1 ∧ jump g z.2=1) :
    Cert L M c d n (L*M-(missing Z W H).card) := by
  have clean (z) (hz : z ∈ missing Z W H) : 0 ≤ jump f z.1 ∧ 0 ≤ jump g z.2 :=
    ⟨by rw [(vac _ hz).1]; decide,by rw [(vac _ hz).2]; decide⟩
  have dir (k) : directed f g (Z k) := by
    unfold directed
    rcases ok.dir k with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]
      exact ⟨(u.first _).1,(v.second _).1⟩
    · rw [p,q]
      exact ⟨(u.second _).1,(v.first _).1⟩
  have bd := bounds ok u v e j clean dir
  refine ⟨Fin n,inferInstance,fun k => mapped f g (Z k),by simp,?_,?_,?_,?_⟩
  · intro k
    simp only [mapped]
    split
    · rcases ok.dir k with ⟨p,q⟩|⟨p,q⟩
      · left
        simp only [p,q]
        exact ⟨(u.first _).2,(v.second _).2⟩
      · right
        simp only [p,q]
        exact ⟨(u.second _).2,(v.first _).2⟩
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
    have u0 : change f 0 W = L := by simp [change,e,u.zero]
    have v0 : change g 0 H = M := by simp [change,j,v.zero]
    rw [u0,v0,← Nat.cast_mul,← Nat.cast_add] at eq
    have exactArea := (Nat.cast_inj (R:=ℤ)).mp eq
    apply Nat.sub_le_iff_le_add.mpr
    rw [← exactArea,add_comm]


theorem transport (ok : Good Z W H a b) (area : W*H=n*(a*b)+K)
    (u : Safe a b c d f) (v : Safe a b c d g)
    (e : f W=L) (j : g H=M)
    (vac : ∀ z ∈ missing Z W H, jump f z.1=1 ∧ jump g z.2=1)
    (hc : 0<c) (hd : 0<d) (target : L*M=t*(c*d)+K) :
    RealPacks L M c d t := by
  have cert := certificate ok u v e j vac
  rw [ok.waste area,target,Nat.add_sub_cancel] at cert
  exact cert.sound hc hd

#print axioms certificate
#print axioms transport
end PalletLoading.Waste
