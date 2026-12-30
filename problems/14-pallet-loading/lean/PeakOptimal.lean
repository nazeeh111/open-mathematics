import PeakAssembly

/-! The five-input decision equivalence for the central-residue
family. Both polarities refer to the original real-coordinate
predicate. The only data hypotheses on a normalized board are the
two shape equations and the parameter conditions in Case. -/
namespace PalletLoading.Central
open Lines Grids

variable {A B a c n d Q : ℕ}

theorem Case.no_last (h : Case d Q) :
    ¬ RealPacks (wall d Q) (roof d) 19 (side d) (floorCount d Q) := by
  intro p
  obtain ⟨Z,u,v,m,D,g,s⟩ := Columns.necessary h p
  exact s.impossible h g

theorem Case.optimal (h : Case d Q) :
    RealPacks (wall d Q) (roof d) 19 (side d) n ↔ n≤lower d Q := by
  refine ⟨?_,h.fits⟩
  intro p
  have hi := h.interval.2 n p
  by_contra! bad
  have pos := h.positive
  have eq : n=floorCount d Q := by unfold lower at *; omega
  exact h.no_last (eq ▸ p)

private theorem reverse_tiles (p : RealPacks A B a c n) : RealPacks A B c a n := by
  obtain ⟨w,t,dir,rest⟩ := p
  exact ⟨w,t,fun i => (dir i).symm,rest⟩

private theorem reverse_walls (p : RealPacks A B a c n) : RealPacks B A a c n := by
  obtain ⟨w,t,x,y,dir,inside,apart⟩ := real_iff_nat.mp p
  refine real_iff_nat.mpr ⟨t,w,y,x,?_,fun i => (inside i).symm,?_⟩
  · intro i
    rcases dir i with ⟨s,h⟩|⟨s,h⟩
    · exact Or.inr ⟨h,s⟩
    · exact Or.inl ⟨h,s⟩
  · intro i j ne
    have := apart i j ne
    omega

/-- For every matching board, the computed allowance is both
necessary and sufficient, including common scales and leftover
wall lengths, either tile order, and both pallet orientations. -/
theorem original_iff (h : Case d Q) (ha : 0<a) (hc : 0<c)
    (matchBoard : Matches A B a c d Q) :
    RealPacks A B a c n ↔ n≤allowance d Q := by
  refine ⟨?_,fun want => (accepted h ha hc matchBoard want).2⟩
  intro p
  have q := (normalize_gcd ha).mp p
  rw [h.matches]
  apply h.optimal.mp
  rcases matchBoard.1 with ⟨wa,wb⟩|⟨wa,wb⟩ <;>
    rcases matchBoard.2 with ⟨ta,tb⟩|⟨ta,tb⟩ <;> rw [wa,wb,ta,tb] at q
  · exact q
  · exact reverse_tiles q
  · exact reverse_walls q
  · exact reverse_walls (reverse_tiles q)

/-- The 26-grid test is complete for this subfamily at every
requested number of tiles. Grids may exceed the requested count. -/
theorem certificate_iff (h : Case d Q) (ha : 0<a) (hc : 0<c)
    (matchBoard : Matches A B a c d Q) :
    RealPacks A B a c n ↔ Cert A B a c 26 (n*(a*c)) :=
  ⟨fun p => (accepted h ha hc matchBoard ((original_iff h ha hc matchBoard).mp p)).1,
   fun cert => cert.sound ha hc⟩

theorem optimum (hd : 3≤d) (hQ : 128≤Q) (residue : Q%19=14) :
    RealPacks (Q*(19*d+2)-30) (15*(19*d+2)-7) 19 (19*d+2) n ↔
      n≤((Q*(19*d+2)-30)*(15*(19*d+2)-7)/(19*(19*d+2)))-1 :=
  (show Case d Q from ⟨hd,hQ,residue⟩).optimal

theorem requested_exact (n : ℕ) :
    RealPacks 2860598462502 411563 19 27438 n ↔ n≤2258328796832 :=
  optimum (d:=1444) (Q:=104256814) (by decide) (by decide) (by decide)

theorem requested_no : ¬ RealPacks 2860598462502 411563 19 27438 2258328796833 :=
  fun p => (by decide : ¬2258328796833≤2258328796832) ((requested_exact _).mp p)

#print axioms Case.no_last
#print axioms Case.optimal
#print axioms original_iff
#print axioms certificate_iff
#print axioms optimum
#print axioms requested_exact
#print axioms requested_no
end PalletLoading.Central
