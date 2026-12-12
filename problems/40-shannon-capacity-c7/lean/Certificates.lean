import Physical
namespace Seven
open Tint

theorem sums_cat {w lo m n a b}
    (x : sums w lo m = a) (y : sums w (lo+m) n = b) :
    sums w lo (m+n) = plus a b := by rw [sums_append,x,y]

def readSlot (z size mask i : Nat) : Nat := (z >>> (size*i)) &&& mask

structure SplitProof (p : Palette) (d : Nat) (s : Book) (j q : Nat) : Prop where
  valid : Valid d s
  length : s.length = j
  outside : (out p.side s).length = q

theorem of_layer {p : Palette} {n d r f}
    (h : Realizes p.side n d r f)
    (iso : ∀ i<n, r.isolated i = true)
    {w : Profile} (num : sums r.weight 0 n = w) :
    SplitProof p d (many n f) w.size w.odd := by
  obtain ⟨hv,hs⟩ := certify h iso num
  exact ⟨hv, (score_size p.side _).symm.trans (congrArg Profile.size hs),
    (sizes p.side _).1.trans (congrArg Profile.odd hs)⟩

theorem SplitProof.inner {p d s j q} (h : SplitProof p d s j q) :
    (inn p.side s).length = j-q := by
  have eq := (sizes p.side s).2
  rw [h.outside,h.length] at eq
  omega

end Seven
