import GridApprox
import Mathlib.Algebra.BigOperators.Fin

/-! Operations on rectangular subproblems with a bound on waste. -/
namespace PalletLoading.Regions
open Finset Grids Lines

variable {a b W H U V k l e f n : ℕ}

def Build (W H a b e : ℕ) : Prop :=
  ∃ k, Cert W H a b k (W*H-e)

theorem Build.turn (z : Build W H a b e) : Build H W a b e := by
  obtain ⟨k,p⟩ := z
  rw [Build,mul_comm H W]
  exact ⟨k,p.turn⟩

theorem Build.next (x : Build W H a b e) (y : Build U H a b f) :
    Build (W+U) H a b (e+f) := by
  obtain ⟨k,p⟩ := x
  obtain ⟨l,q⟩ := y
  refine ⟨k+l,(p.next q).weaken le_rfl ?_⟩
  rw [add_mul]
  omega

theorem Build.above (x : Build W H a b e) (y : Build W V a b f) :
    Build W (H+V) a b (e+f) :=
  (x.turn.next y.turn).turn

theorem Build.strip (f : Fill a b H) (t : ℕ) : Build (t*(a*b)) H a b 0 := by
  exact ⟨2,f.strip t⟩

theorem Build.periods (z : Build W H a b e) (w : Fill a b W) (h : Fill a b H)
    (u v : ℕ) : Build (W+u*(a*b)) (H+v*(a*b)) a b e := by
  obtain ⟨k,p⟩ := z
  exact ⟨k+4,Cert.extend w h p u v⟩

theorem Build.grid (x : b ∣ W) (y : a ∣ H) : Build W H a b 0 := by
  exact ⟨1,one ⟨0,0,W,H⟩ (Or.inr ⟨x,y⟩) (by simp [Within])⟩

private def shift (s r : Box) : Box :=
  ⟨s.x+r.x,s.y+r.y,r.w,r.h⟩

private def Sub (s r : Box) : Prop :=
  s.x ≤ r.x ∧ r.x+r.w ≤ s.x+s.w ∧ s.y ≤ r.y ∧ r.y+r.h ≤ s.y+s.h

private theorem sub_shift (s r : Box) (h : Within s.w s.h r) :
    Sub s (shift s r) := by
  unfold Sub shift
  dsimp
  unfold Within at h
  omega

private theorem fit {s r : Box} (p : Within W H s) (h : Sub s r) : Within W H r := by
  unfold Within at p ⊢
  unfold Sub at h
  omega

private theorem apart {s t r v : Box} (p : Apart s t) (l : Sub s r) (k : Sub t v) : Apart r v := by
  unfold Apart at p ⊢
  unfold Sub at l k
  omega

/-- Pack subrectangles, allowing some rectangular parts to be empty.
The list specifies the loss assigned to each part. -/
theorem assemble (L : List (Box × ℕ))
    (ok : ∀ z ∈ L, Within W H z.1)
    (sep : L.Pairwise (fun z y => Apart z.1 y.1))
    (build : ∀ z ∈ L, Build z.1.w z.1.h a b z.2)
    (cost : W*H + (L.map Prod.snd).sum ≤
      (L.map (fun z => z.1.w*z.1.h)).sum + e) :
    Build W H a b e := by
  classical
  let P (i : Fin L.length) := (L.get i).1
  let E (i : Fin L.length) := (L.get i).2
  have part (i : Fin L.length) : ∃ (I : Type) (_ : Fintype I) (p : I → Box),
      (∀ j, Aligned a b (p j)) ∧ (∀ j, Within (P i).w (P i).h (p j)) ∧
      (∀ j k, j ≠ k → Apart (p j) (p k)) ∧
      (P i).w*(P i).h ≤ (∑ j, (p j).w*(p j).h) + E i := by
    obtain ⟨_,I,r,p,_,d,y,s,t⟩ := build (L.get i) (L.get_mem i)
    exact ⟨I,r,p,d,y,s,Nat.sub_le_iff_le_add.mp t⟩
  choose I inst p d y s t using part
  letI (i : Fin L.length) : Fintype (I i) := inst i
  let J := Σ i, I i
  let g (u : J) := shift (P u.1) (p u.1 u.2)
  have inside (u : J) : Sub (P u.1) (g u) := sub_shift _ _ (y _ _)
  refine ⟨Fintype.card J,J,inferInstance,g,le_rfl,fun u => d u.1 u.2,
    fun u => fit (ok _ (L.get_mem u.1)) (inside u),?_,?_⟩
  · rintro ⟨i,j⟩ ⟨m,k⟩ ne
    rcases lt_trichotomy i m with h|h|h
    · exact apart (List.pairwise_iff_get.mp sep i m h) (inside ⟨i,j⟩) (inside ⟨m,k⟩)
    · subst m
      have r := s i j k (fun q => ne (by rw [q]))
      simp only [g,shift,Apart] at r ⊢
      omega
    · have z := apart (List.pairwise_iff_get.mp sep m i h) (inside ⟨m,k⟩) (inside ⟨i,j⟩)
      unfold Apart at z ⊢
      omega
  · have total := sum_le_sum (s:=univ) (fun i _ => t i)
    rw [sum_add_distrib] at total
    have loss : ∑ i, E i = (L.map Prod.snd).sum :=
      Fin.sum_univ_fun_getElem L Prod.snd
    have area : ∑ i, (P i).w*(P i).h = (L.map (fun z => z.1.w*z.1.h)).sum :=
      Fin.sum_univ_fun_getElem L (fun z => z.1.w*z.1.h)
    rw [loss,area] at total
    simp only [J,g,shift,Fintype.sum_sigma]
    omega

/-- The covered area is an integral multiple of the tile area. -/
theorem Build.round (z : Build W H a b e) (ha : 0<a) (hb : 0<b)
    (enough : e + n*(a*b) < W*H + a*b) : RealPacks W H a b n := by
  obtain ⟨k,I,r,p,h,d,y,s,t⟩ := z
  have div : a*b ∣ (∑ i, (p i).w*(p i).h) := by
    refine Finset.dvd_sum fun i _ => ?_
    rcases d i with ⟨w,h⟩|⟨w,h⟩
    · exact Nat.mul_dvd_mul w h
    · rw [mul_comm a b]
      exact Nat.mul_dvd_mul w h
  obtain ⟨m,hm⟩ := div
  have le : n≤m := by
    by_contra! l
    have u := Nat.mul_le_mul_left (a*b) (show m+1 ≤ n by omega)
    rw [mul_add,mul_one,mul_comm (a*b) n] at u
    omega
  have c : Cert W H a b k (n*(a*b)) := by
    refine ⟨I,r,p,h,d,y,s,?_⟩
    rw [hm,mul_comm n]
    exact Nat.mul_le_mul_left _ le
  exact c.sound ha hb

theorem upper (p : RealPacks W H a b n) (hb : 0<b) :
    n*(a*b)+bar W H b ≤ W*H := by
  obtain ⟨Z,g⟩ := integer_boxes p
  have size : (cover Z).card=n*(a*b) := by
    unfold cover
    rw [card_biUnion (by intro i _ j _ h; exact g.sep i j h)]
    have tile (i) : (Z i).cells.card=a*b := by
      rw [Box.size]
      rcases g.dir i with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,Nat.mul_comm]
    rw [sum_congr rfl (fun i _ => tile i)]
    simp
  have e := sum_sdiff g.sub (f:=fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,size,Box.size,board] at e
  change (missing Z W H).card+n*(a*b)=W*H at e
  have := g.bar_le (Or.inr rfl) hb
  omega

#print axioms assemble
#print axioms Build.round
end PalletLoading.Regions
