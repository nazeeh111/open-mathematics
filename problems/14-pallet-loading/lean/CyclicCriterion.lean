import BuildArray
import LineBalance

namespace PalletLoading.Lines

/-- Real-coordinate packing is equivalent to a constant-parameter array
if each edge has a unique filling sum and the positive excess is smaller
than both tile sides. No bound on the number of tiles is assumed. -/
theorem cyclic_iff {W H a b n K A B C D : ℕ} (ne : a ≠ b)
    (hH : Unique a b H A B) (hW : Unique a b W C D)
    (area : W*H = n*(a*b)+K) (kp : 0 < K) (ka : K < a) (kb : K < b) :
    RealPacks W H a b n ↔ Pattern W H a b K ∨ Pattern W H b a K := by
  constructor
  · intro p
    obtain ⟨r,s,u,v,g⟩ := equations ne hH hW area ka kb p
    have da := g.smod
    have db := g.vmod
    rw [hH.1] at da db
    push_cast at da db
    rcases signs kp ka kb g.prodA g.prodB g.x da db with neg|neg
    · exact .inl (from_products kp hH.1 hW.1 g.prodA g.prodB g.x g.y
        g.rmod g.smod g.umod g.vmod neg)
    · have hh : H=b*B+a*A := hH.1.trans (Nat.add_comm _ _)
      have hw : W=b*D+a*C := hW.1.trans (Nat.add_comm _ _)
      exact .inr (from_products kp hh hw g.prodB g.prodA ((add_comm _ _).trans g.x)
        ((add_comm _ _).trans g.y) g.umod g.vmod g.rmod g.smod neg)
  · rintro (p|p)
    · exact p.fits (by omega) (by omega) area
    · exact flip_tiles (p.fits (by omega) (by omega) (by rw [Nat.mul_comm b a]; exact area))

#print axioms cyclic_iff

end PalletLoading.Lines
