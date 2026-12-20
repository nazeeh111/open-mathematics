import Root

namespace Quartic.System
noncomputable section
open Classical
variable {E V : Type} {G : System V E} {r : V}

theorem sumAsTest (X : List V) (c : Chain E → Bool) (vs : List (Chain E))
    (closed : ∀ z ∈ vs, G.Closed r z) :
    ∃ a, G.Closed r a ∧ ∀ y,
      BitSum (fun v => c v && G.test X v y) vs = G.test X a y := by
  induction vs with
  | nil =>
    refine ⟨zero, ⟨fun _ => rfl,fun _ => rfl⟩, fun y => ?_⟩
    exact (zeroTest X y).symm
  | cons v vs ih =>
    obtain ⟨a,ha,eq⟩ := ih (fun z hz => closed z (.tail _ hz))
    cases h : c v with
    | false =>
      refine ⟨a,ha,fun y => ?_⟩
      rw [BitSum,h,eq]
      simp
    | true =>
      refine ⟨plus v a,closedSum (closed v (.head _)) ha,fun y => ?_⟩
      rw [BitSum,h,eq,addTest]
      simp

/-- Use any list of distinct tests sufficient for the radical hypothesis. -/
theorem radical (X : List V) (vs : List (Chain E)) (once : vs.Nodup)
    (closed : ∀ z ∈ vs, G.Closed r z)
    (q : Chain E) (even : G.Even q)
    (h : Chain E → Bool) (lin : AdditiveOn (G.Closed r) h)
    (condition : ∀ y, G.Closed r y → (∀ z ∈ vs, G.test X z y = false) →
        h y = G.test X q y) :
    ∃ x, G.Even x ∧ G.atSite x r = G.atSite q r ∧
      ∀ y, G.Closed r y → h y = G.test X x y := by
  let t := fun y => h y ^^ G.test X q y
  have lin' : AdditiveOn (G.Closed r) t := by
    intro a b ha hb
    simp only [t,lin a b ha hb,linearTest X q a b ha hb]
    exact (show ∀ i j k l : Bool, (i ^^ j ^^ (k ^^ l)) = (i ^^ k ^^ (j ^^ l))
      by decide) _ _ _ _
  obtain ⟨c,hc⟩ := Quartic.annihilator (G.Closed r)
    (fun _ _ => closedSum) vs once (G.test X) (fun z => linearTest X z) t lin'
    (fun y hy z => by simp only [t,condition y hy z,Bool.xor_self])
  obtain ⟨a,ha,eq⟩ := sumAsTest X c vs closed
  refine ⟨plus q a,G.plusEven even ha.1,sameTurn ha.2,fun y hy => ?_⟩
  have e : (h y ^^ G.test X q y) = G.test X a y := (hc y hy).trans (eq y)
  rw [addTest,← e]
  exact (show ∀ i j : Bool, i = (j ^^ (i ^^ j)) by decide) _ _

theorem prescribed (g : G.Graph) (X : List V) (vs : List (Chain E)) (once : vs.Nodup)
    (closed : ∀ z ∈ vs, G.Closed r z)
    (q : Chain E) (even : G.Even q) (turn : G.atSite q r ≠ (false,false))
    (h : Chain E → Bool) (lin : AdditiveOn (G.Closed r) h)
    (condition : ∀ y, G.Closed r y → (∀ z ∈ vs, G.test X z y = false) →
        h y = G.test X q y) :
    ∃ x, G.Even x ∧ G.atSite x r = G.atSite q r ∧ G.degree x r = 2 ∧
      G.degree (neg x) r = 2 ∧ G.atSite (neg x) r = G.atSite q r ∧
      G.CyclePartition (G.adjusted r h) x ∧ G.CyclePartition (G.adjusted r h) (neg x) ∧
      G.CyclePartition (G.adjusted r h) total := by
  obtain ⟨x,ex,eq,rep⟩ := radical X vs once closed q even h lin condition
  obtain ⟨a,b,c⟩ := splittingTurn ex (by rwa [eq] : G.atSite x r ≠ (false,false))
  exact ⟨x,ex,eq,a,b,c.trans eq,pairedLayers g X ex rep⟩

end
end Quartic.System
