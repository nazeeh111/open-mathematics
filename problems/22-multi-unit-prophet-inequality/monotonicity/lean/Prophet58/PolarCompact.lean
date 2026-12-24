import Prophet58.PolarBid

/-! Compactness with a price continuous on the action interval.
At zero action and zero tangent the slope equation is retained as a
closed relation. There is no division by a possibly vanishing number. -/
namespace Prophet58.Polar.Charge
noncomputable section
open Set

variable {m j b : ℕ} {cap : ℝ}

def pairs (G : Charge cap) (m j b : ℕ) : Set (ℝ × ℝ) :=
  {a | G.Bid m j b a.1 a.2}

namespace Param

abbrev Input := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ)

def box (cap : ℝ) (L R : Set (ℝ × ℝ)) : Set Input :=
  (L ×ˢ R) ×ˢ (Icc 0 cap ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

def allowed : Set Input :=
  {q | (q.1.1.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.1.2.1) ∧
    q.2.1*(q.2.2.2-q.1.1.1) = (1-q.2.1)*q.2.2.1*(q.1.2.1-q.2.2.2)}

def costPart (m : ℕ) (q : Input) :=
  mix q.2.1 q.1.1.2 q.1.2.2 +
    (1-q.2.1)*(q.2.2.2+(q.1.2.1-q.2.2.2)*q.2.2.1^(m+2))

def joint (G : Charge cap) (m : ℕ) (q : Input) :=
  (q.2.2.2, costPart m q + G.price q.2.1)

theorem closed : IsClosed allowed := by
  have a : IsClosed {q : Input | q.1.1.1 ≤ q.2.2.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have b : IsClosed {q : Input | q.2.2.2 ≤ q.1.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have c : IsClosed {q : Input | q.2.1*(q.2.2.2-q.1.1.1) =
      (1-q.2.1)*q.2.2.1*(q.1.2.1-q.2.2.2)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact (a.inter b).inter c

theorem compact (G : Charge cap) (m : ℕ) (h : ContinuousOn G.price (Icc 0 cap))
    {L R : Set (ℝ × ℝ)} (l : IsCompact L) (r : IsCompact R) :
    IsCompact (joint G m '' (box cap L R ∩ allowed)) := by
  have A : IsCompact (box cap L R) :=
    (l.prod r).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have cp : Continuous (costPart m) := by unfold costPart mix; fun_prop
  have ca : Continuous (fun q : Input => q.2.1) := by fun_prop
  have cs : Continuous (fun q : Input => q.2.2.2) := by fun_prop
  have i : MapsTo (fun q : Input => q.2.1) (box cap L R ∩ allowed) (Icc 0 cap) :=
    fun _ hq => hq.1.2.1
  apply (A.inter_right closed).image_of_continuousOn
  exact cs.continuousOn.prodMk (cp.continuousOn.add (h.comp ca.continuousOn i))

end Param

def raiseCost (a : ℝ × ℝ) := (a.1,a.2+a.1)

theorem pairs_succ (G : Charge cap) (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1) :
    G.pairs m (j+1) (b+1) =
      (G.pairs m j (b+1) ∪ raiseCost '' G.pairs m (j+1) b) ∪
      Param.joint G m '' (Param.box cap (G.pairs m j (b+1)) (G.pairs m (j+1) b) ∩
        Param.allowed) := by
  ext ⟨x,C⟩
  constructor
  · intro h
    change G.Bid m (j+1) (b+1) x C at h
    cases h with
    | zero => exact .inl (.inl (Bid.zero _ _))
    | keep h => exact .inl (.inl h)
    | @reject _ _ s D h => exact .inl (.inr ⟨(x,D),h,rfl⟩)
    | @step _ _ u v A B p t s l r hp hcap ht hs he =>
      have h0 := (l.minorant hc pc).left.trans hs.1
      have h1 := hs.2.trans (r.minorant hc pc).right
      exact .inr ⟨(((u,A),(v,B)),p,t,x),⟨⟨⟨l,r⟩,⟨hp,hcap⟩,ht,⟨h0,h1⟩⟩,
        ⟨hs.1,hs.2⟩,he⟩,rfl⟩
  · rintro ((a | ⟨q,hq,e⟩) | ⟨q,hq,e⟩)
    · exact Bid.keep a
    · rw [← e]
      exact Bid.reject (x := q.1) (C := q.2) hq
    · rw [← e]
      exact Bid.step (u := q.1.1.1) (A := q.1.1.2) (v := q.1.2.1) (B := q.1.2.2)
        (x := q.2.2.2) (p := q.2.1) (t := q.2.2.1)
        hq.1.1.1 hq.1.1.2 hq.1.2.1.1 hq.1.2.1.2 hq.1.2.2.1 hq.2.1 hq.2.2

theorem compact (G : Charge cap) (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1)
    (h : ContinuousOn G.price (Icc 0 cap)) : IsCompact (G.pairs m j b) := by
  induction j generalizing b with
  | zero =>
    have eq : G.pairs m 0 b = {(0,0)} := by
      ext ⟨x,C⟩
      constructor
      · intro e
        change G.Bid m 0 b x C at e
        cases e
        rfl
      · intro e
        rw [show (x,C) = (0,0) from e]
        exact Bid.zero _ _
    rw [eq]
    exact isCompact_singleton
  | succ j outer =>
    induction b with
    | zero =>
      have eq : G.pairs m (j+1) 0 = G.pairs m j 0 ∪ {(1,0)} := by
        ext ⟨x,C⟩
        constructor
        · intro e
          change G.Bid m (j+1) 0 x C at e
          cases e with
          | zero => exact .inl (Bid.zero _ _)
          | last => exact .inr rfl
          | keep u => exact .inl u
        · rintro (u|u)
          · exact Bid.keep u
          · rw [show (x,C) = (1,0) from u]
            exact Bid.last _
      rw [eq]
      exact (outer 0).union isCompact_singleton
    | succ b inner =>
      rw [pairs_succ G m j b hc pc]
      have ct : Continuous raiseCost := by unfold raiseCost; fun_prop
      exact ((outer (b+1)).union (inner.image ct)).union
        (Param.compact G m h (outer (b+1)) inner)

end
end Prophet58.Polar.Charge
