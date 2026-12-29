import KernelObstruction

/-! Why Edge.forbidden assumes both sides exceed two. For 2 by b with
odd b, a four-grid ring reaches the area floor for one period. Adding
full strips yields the same result for every positive period count. -/
namespace BookBoundary
open PalletLoading PalletLoading.Grids PalletLoading.Lines
variable {b : ℕ}

def ringBoxes (b : ℕ) : List Box :=
  [⟨0,0,b+1,b⟩,⟨b+1,0,b,b+1⟩,⟨b,b+1,b+1,b⟩,⟨0,b,b,b+1⟩]

theorem ring_cert (even : 2∣b+1) :
    Cert (2*b+1) (2*b+1) 2 b 4 (4*b*(b+1)) := by
  have aligned : ∀ p∈ringBoxes b, Aligned 2 b p := by
    simp [ringBoxes,Aligned,even]
  have inside : ∀ p∈ringBoxes b, Within (2*b+1) (2*b+1) p := by
    simp [ringBoxes,Within]
    omega
  have sep : (ringBoxes b).Pairwise Apart := by
    simp [ringBoxes,List.pairwise_cons,Apart]
  have area : ((ringBoxes b).map Samples.Weight).sum=4*b*(b+1) := by
    simp [ringBoxes,Samples.Weight]
    ring
  rw [←area]
  exact Samples.list_cert _ aligned inside sep

theorem two_rows (even : 2∣b+1) (m : ℕ) :
    Cert ((m+1)*(2*b)+1) (2*b+1) 2 b 6 (((m+1)*(2*b+1)+1)*(2*b)) := by
  have fill : Fill 2 b (2*b+1) := by
    obtain ⟨k,e⟩ := even
    exact ⟨k,1,by omega⟩
  have C := (fill.strip m).next (ring_cert even)
  rw [show (m+1)*(2*b)+1=m*(2*b)+(2*b+1) by ring,
      show ((m+1)*(2*b+1)+1)*(2*b)=m*(2*b)*(2*b+1)+4*b*(b+1) by ring]
  exact C

theorem exact_boundary (hb : 0<b) (even : 2∣b+1) (m n : ℕ) :
    RealPacks ((m+1)*(2*b)+1) (2*b+1) 2 b n ↔ n≤(m+1)*(2*b+1)+1 := by
  constructor
  · intro h
    have area := Regions.upper h hb
    have e : ((m+1)*(2*b)+1)*(2*b+1)=((m+1)*(2*b+1)+1)*(2*b)+1 := by ring
    by_contra bad
    have larger := Nat.mul_le_mul_right (2*b) (show (m+1)*(2*b+1)+1+1≤n by omega)
    rw [add_mul,one_mul] at larger
    omega
  · exact fun h => Samples.restrict ((two_rows even m).sound (by decide) hb) h

#print axioms ring_cert
#print axioms two_rows
#print axioms exact_boundary
end BookBoundary
