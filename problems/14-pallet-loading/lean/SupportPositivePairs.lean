import SupportPositive

/-! Strictly positive two-test certificates. Each probe can use the
same unit for both images of one selected side. The two probes may
choose different sides. Both their size and the set of available tests
are independent of the requested total. -/

namespace PalletLoading.Support

variable {W H a b k l n N d u v : ℕ}

abbrev Probe.Positive (p : Probe) : Prop :=
  0<p.u ∧ 0<p.v ∧ 0<p.r ∧ 0<p.s ∧ 0<p.m

abbrev Probe.Normal (p : Probe) : Prop :=
  (p.u=p.m ∧ p.r=p.m) ∨ (p.v=p.m ∧ p.s=p.m)

theorem Probe.valid_of_normal {p : Probe} (pos : p.Positive) (unit : p.Normal) : p.Valid := by
  refine ⟨pos.2.2.2.2,?_⟩
  rcases unit with ⟨u,r⟩|⟨v,s⟩
  · exact ⟨Or.inr (by rw [r]),Or.inl (by rw [u])⟩
  · exact ⟨Or.inl (by rw [v]),Or.inr (by rw [s])⟩

private theorem swap (ha : 0<a) (hb : 0<b) :
    wall W a b u v = wall W b a v u :=
  le_antisymm ((wall_le_iff ha hb).mpr (exchange ((wall_le_iff hb ha).mp le_rfl)))
    ((wall_le_iff hb ha).mpr (exchange ((wall_le_iff ha hb).mp le_rfl)))

/-- A bound on the sign representatives supplies a sufficient family
of probes for all possible orientation counts simultaneously. -/
theorem Represents.positive_iff (rep : Represents W H N) (size : scaleSize W H≤N)
    (small : N<2^d) (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔
    ∀ p : Probe, p.Positive → p.Normal → p.FitsBits d → p.Admits W H a b k l := by
  constructor
  · exact fun h p hp unit _ => (compatible_iff ha hb).mp h p (Probe.valid_of_normal hp unit)
  intro tests
  apply (rep.positive_units size ha hb).mpr
  constructor
  · intro m z w hm hz hw sm sz sw
    exact tests ⟨m,z,m,w,m⟩ ⟨hm,hz,hm,hw,hm⟩ (Or.inl ⟨rfl,rfl⟩)
      ⟨sm.trans_lt small,sz.trans_lt small,sm.trans_lt small,sw.trans_lt small,sm.trans_lt small⟩
  · intro m z w hm hz hw sm sz sw
    have h := tests ⟨z,m,w,m,m⟩ ⟨hz,hm,hw,hm,hm⟩ (Or.inr ⟨rfl,rfl⟩)
      ⟨sz.trans_lt small,sm.trans_lt small,sw.trans_lt small,sm.trans_lt small,sm.trans_lt small⟩
    change k*(m*w)+l*(z*m)+Lines.bar (wall W a b z m) (wall H a b w m) m ≤
      wall W a b z m * wall H a b w m at h
    rw [swap ha hb,swap (W:=H) ha hb,add_comm (k*(m*w))] at h
    exact h

/-- The original checker needs no changes. Intersecting the intervals
also works for this restricted family of positive, normalized probes. -/
theorem Represents.positive_bits_iff (rep : Represents W H N) (size : scaleSize W H≤N)
    (small : N<2^d) (ha : 0<a) (hb : 0<b) :
    (∃ p q : Probe, p.Positive ∧ q.Positive ∧ p.Normal ∧ q.Normal ∧
      p.FitsBits d ∧ q.FitsBits d ∧ verify W H a b n p q=true) ↔
      ¬∃ k l, k+l=n ∧ Compatible W H a b k l := by
  constructor
  · rintro ⟨p,q,_,_,_,_,_,_,yes⟩
    exact (verify_iff ha hb).mp ⟨p,q,yes⟩
  intro none
  by_contra absent
  let I (p : Probe) := p.span W H a b n
  let ok (p : Probe) := p.Positive ∧ p.Normal ∧ p.FitsBits d
  have one : 1<2^d := by unfold scaleSize at size; omega
  have base : ∃ p, ok p :=
    ⟨⟨1,1,1,1,1⟩,by decide,by decide,one,one,one,one,one⟩
  have ub (p : Probe) (_ : ok p) : (I p).2≤n := by
    dsimp only [I,Probe.span]
    unfold interval
    split_ifs <;> omega
  have pairs (p q : Probe) (hp : ok p) (hq : ok q) : (I p).1 ≤ (I q).2 := by
    apply le_of_not_gt
    intro bad
    apply absent
    refine ⟨p,q,hp.1,hq.1,hp.2.1,hq.2.1,hp.2.2,hq.2.2,?_⟩
    simp only [verify,decide_eq_true_eq]
    refine ⟨ha,hb,Probe.valid_of_normal hp.1 hp.2.1,Probe.valid_of_normal hq.1 hq.2.1,?_⟩
    change min (I p).2 (I q).2 < max (I p).1 (I q).1
    omega
  obtain ⟨k,hk,h⟩ := pairwise ok I base ub pairs
  exact none ⟨k,n-k,by omega,(rep.positive_iff size small ha hb).mpr
    (fun p hp hunit sp => (p.span_iff.mp (h p ⟨hp,hunit,sp⟩)).2)⟩

/-- The established radius suffices with the count set to zero,
even with all entries required to be positive. -/
theorem positive_bits_iff (ha : 0<a) (hb : 0<b) :
    (∃ p q : Probe, p.Positive ∧ q.Positive ∧ p.Normal ∧ q.Normal ∧
      p.FitsBits (bits W H 0) ∧ q.FitsBits (bits W H 0) ∧
      verify W H a b n p q=true) ↔ ¬∃ k l, k+l=n ∧ Compatible W H a b k l :=
  (positive_bound W H).1.positive_bits_iff (positive_bound W H).2 (radius_lt W H 0) ha hb

#print axioms positive_bits_iff
#print axioms Probe.valid_of_normal
#print axioms Represents.positive_iff
#print axioms Represents.positive_bits_iff
end PalletLoading.Support
