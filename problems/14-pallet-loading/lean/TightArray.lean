import BarBound
import Normalize

/-! Each modulus may use a sparse vacancy bound or equality in the bar
bound. The hypotheses allow *zero* representations of either edge. -/
namespace PalletLoading
namespace Lines
open Finset

variable {n W H a b m K A B C D : ℕ} {Z : Fin n → Box}

theorem Good.clean (g : Good Z W H a b) (hm : m=a ∨ m=b)
    (mp : 0<m) (area : W*H=n*(a*b)+K) (kp : 0<K)
    (h : K<m ∨ K=bar W H m) : Clean m (missing Z W H) := by
  have eq := g.waste area
  rcases h with h|h
  · exact ⟨avoid _ _ (eq.trans_lt h),avoid _ _ (eq.trans_lt h)⟩
  · exact g.tight hm mp (kp.trans_eq eq.symm) (eq.trans h)

theorem Good.has_rep (g : Good Z W H a b) (hn : 0<n) (ne : a ≠ b)
    {i j : ℕ} (hi : i<a) (hj : j<b)
    (xi : Misses Prod.fst (missing Z W H) a i)
    (xj : Misses Prod.fst (missing Z W H) b j)
    (h : AtMostOne a b H) : ∃ A B, Unique a b H A B := by
  let t : Fin n := ⟨0,hn⟩
  have hw := card_le_card (g.xL t)
  rw [Box.xs,axis_card,axis_card] at hw
  have free : ∃ x ∈ axis 0 W, ∀ y ∈ axis 0 H, (x,y) ∉ missing Z W H := by
    rcases g.dir t with d|d
    · exact ⟨i,axis_mem.mpr (by omega),fun y _ e => xi (i,y) e (Nat.mod_eq_of_lt hi)⟩
    · exact ⟨j,axis_mem.mpr (by omega),fun y _ e => xj (j,y) e (Nat.mod_eq_of_lt hj)⟩
  obtain ⟨x,hx,ho⟩ := free
  have he := (g.full hx ho).symm.trans (g.by_width ne x)
  exact ⟨_,_,he,fun u v eq => h u v _ _ eq he⟩

theorem Good.clean_equations (g : Good Z W H a b) (hn : 0<n) (ne : a ≠ b)
    (hu : AtMostOne a b H) (hv : AtMostOne a b W) (area : W*H=n*(a*b)+K)
    (ca : Clean a (missing Z W H)) (cb : Clean b (missing Z W H)) :
    ∃ A B C D : ℕ, Unique a b H A B ∧ Unique a b W C D ∧
    ∃ r s u v : ℤ, Equations W H a b A B C D K r s u v ∧ s<a ∧ v<b := by
  obtain ⟨⟨i,hi,xi⟩,⟨j,hj,yj⟩⟩ := ca
  obtain ⟨⟨k,hk,xk⟩,⟨l,hl,yl⟩⟩ := cb
  obtain ⟨A,B,uh⟩ := g.has_rep hn ne hi hk xi xk hu
  obtain ⟨C,D,uw⟩ := g.flip.has_rep hn ne hj hl (misses_flip yj) (misses_flip yl) hv
  have h₁ := g.product (.inl rfl) hi hj xi yj
  have h₂ := g.product (.inr rfl) hk hl xk yl
  rw [g.waste area] at h₁ h₂
  refine ⟨A,B,C,D,uh,uw,_,_,_,_,⟨h₁,h₂,g.balance ne uh area hi hk xi xk,
    g.flip.balance ne uw ((Nat.mul_comm H W).trans area) hj hl
      (misses_flip yj) (misses_flip yl),?_,?_,?_,?_⟩,
    remainder_lt hj H,remainder_lt hl H⟩ <;>
    rw [sub_sub_cancel] <;> exact dvd_mul_right _ _

theorem tight_iff (hn : 0<n) (ne : a ≠ b) (ap : 0<a) (bp : 0<b)
    (hu : AtMostOne a b H) (hv : AtMostOne a b W)
    (area : W*H=n*(a*b)+K) (kp : 0<K)
    (pa : K<a ∨ K=bar W H a) (pb : K<b ∨ K=bar W H b) :
    RealPacks W H a b n ↔ Pattern W H a b K ∨ Pattern W H b a K := by
  constructor
  · intro p
    obtain ⟨Z,c⟩ := integer_boxes p
    obtain ⟨A,B,C,D,hH,hW,r,s,u,v,g,ka,kb⟩ :=
      c.clean_equations hn ne hu hv area (c.clean (.inl rfl) ap area kp pa)
        (c.clean (.inr rfl) bp area kp pb)
    have da := g.smod
    have db := g.vmod
    rw [hH.1] at da db
    push_cast at da db
    rcases signs_of_lt kp ka kb g.prodA g.prodB g.x da db with neg|neg
    · exact .inl (from_products kp hH.1 hW.1 g.prodA g.prodB g.x g.y
        g.rmod g.smod g.umod g.vmod neg)
    · have hh : H=b*B+a*A := hH.1.trans (Nat.add_comm _ _)
      have hw : W=b*D+a*C := hW.1.trans (Nat.add_comm _ _)
      exact .inr (from_products kp hh hw g.prodB g.prodA ((add_comm _ _).trans g.x)
        ((add_comm _ _).trans g.y) g.umod g.vmod g.rmod g.smod neg)
  · rintro (p|p)
    · exact p.fits (by omega) (by omega) area
    · exact flip_tiles (p.fits (by omega) (by omega) (by rw [Nat.mul_comm b a]; exact area))

end Lines
namespace Acceptance

/-- The simultaneous equality case and mixed cases in the five original
integers. Each disjunction is chosen independently. -/
theorem original_tight (A B a b n k : ℕ) (ha : 0<a) (hn : 0<n)
    (hp : (let g := a.gcd b
           let u := a/g
           let v := b/g
           0<u ∧ 0<v ∧ u ≠ v ∧ Lines.AtMostOne u v (B/g) ∧ Lines.AtMostOne u v (A/g) ∧
           (A/g)*(B/g)=n*(u*v)+k ∧ 0<k ∧
           (k<u ∨ k=Lines.bar (A/g) (B/g) u) ∧
           (k<v ∨ k=Lines.bar (A/g) (B/g) v))) :
    RealPacks A B a b n ↔
      (let g := a.gcd b
       layouts (A/g) (B/g) (a/g) (b/g) k ∨ layouts (A/g) (B/g) (b/g) (a/g) k) := by
  rw [normalize_gcd ha]
  obtain ⟨ap,bp,ne,hu,hv,area,hk,hka,hkb⟩ := hp
  exact Lines.tight_iff hn ne ap bp hu hv area hk hka hkb

#print axioms original_tight

end Acceptance
end PalletLoading
