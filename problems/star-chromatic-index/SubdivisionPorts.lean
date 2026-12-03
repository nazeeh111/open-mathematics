import Lean

namespace SubdivisionPorts

abbrev Arm (E : Type) := E × Bool

def other {E : Type} (a : Arm E) : Arm E := (a.1, !a.2)

@[simp] theorem other_other {E : Type} (a : Arm E) : other (other a) = a := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

variable {V E C : Type}

def Incident (hub : Arm E → V) (a : Arm E) (x y : V ⊕ E) : Prop :=
  (x = .inl (hub a) ∧ y = .inr a.1) ∨
  (x = .inr a.1 ∧ y = .inl (hub a))

def Proper (hub : Arm E → V) (color : Arm E → C) : Prop :=
  (∀ ⦃a b⦄, hub a = hub b → a ≠ b → color a ≠ color b) ∧
  (∀ a, color a ≠ color (other a))

def Missing (hub : Arm E → V) (color : Arm E → C) (a : Arm E) : Prop :=
  ∀ ⦃b⦄, hub b = hub (other a) → color b ≠ color a

def OneMissing (hub : Arm E → V) (color : Arm E → C) : Prop :=
  ∀ a, Missing hub color a ∨ Missing hub color (other a)

def NoReciprocal (hub : Arm E → V) (color : Arm E → C) : Prop :=
  ∀ ⦃a b⦄, hub a = hub b → a ≠ b →
    color a = color (other b) → color b ≠ color (other a)

private theorem other_of_same_edge ⦃a b : Arm E⦄ (h : a.1 = b.1) (hne : a ≠ b) :
    b = other a := by
  obtain ⟨e, x⟩ := a
  obtain ⟨f, y⟩ := b
  dsimp at h
  subst f
  cases x <;> cases y <;> first | rfl | contradiction

private theorem incident_from_hub {hub : Arm E → V} ⦃a v x⦄
    (h : Incident hub a (.inl v) x) : hub a = v ∧ x = .inr a.1 := by
  rcases h with ⟨h, hx⟩ | ⟨h, _⟩
  · exact ⟨(Sum.inl.inj h).symm, hx⟩
  · cases h

private theorem incident_from_thread {hub : Arm E → V} ⦃a e x⦄
    (h : Incident hub a (.inr e) x) : a.1 = e ∧ x = .inl (hub a) := by
  rcases h with ⟨h, _⟩ | ⟨h, hx⟩
  · cases h
  · exact ⟨(Sum.inr.inj h).symm, hx⟩

private theorem incident_swap {hub : Arm E → V} ⦃a x y⦄
    (h : Incident hub a x y) : Incident hub a y x := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inr ⟨hy, hx⟩
  · exact Or.inl ⟨hy, hx⟩

theorem proper_on_subdivision (hub : Arm E → V) (color : Arm E → C)
    (hp : Proper hub color) ⦃a b x y z⦄
    (ha : Incident hub a x y) (hb : Incident hub b y z) (hne : a ≠ b) :
    color a ≠ color b := by
  cases y with
  | inl y =>
    exact hp.1 ((incident_from_hub (incident_swap ha)).1.trans
      (incident_from_hub hb).1.symm) hne
  | inr y =>
    have hab := other_of_same_edge ((incident_from_thread (incident_swap ha)).1.trans
      (incident_from_thread hb).1.symm) hne
    exact hab.symm ▸ hp.2 a

/-- Every four-edge walk with consecutive distinct arms avoids alternation.
In particular this includes all four-edge paths and four-cycles. -/
theorem no_alternating_walk (hub : Arm E → V) (color : Arm E → C)
    (hm : OneMissing hub color) (hr : NoReciprocal hub color)
    ⦃a b c d x₀ x₁ x₂ x₃ x₄⦄
    (ha : Incident hub a x₀ x₁) (hb : Incident hub b x₁ x₂)
    (hc : Incident hub c x₂ x₃) (hd : Incident hub d x₃ x₄)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hac : color a = color c) (hbd : color b = color d) : False := by
  cases x₂ with
  | inl v =>
    obtain ⟨hbHub, rfl⟩ := incident_from_hub (incident_swap hb)
    obtain ⟨hcHub, rfl⟩ := incident_from_hub hc
    have ha' := other_of_same_edge (incident_from_thread (incident_swap ha)).1.symm
      (Ne.symm hab)
    have hd' := other_of_same_edge (incident_from_thread hd).1.symm hcd
    rw [ha'] at hac
    rw [hd'] at hbd
    exact hr (hbHub.trans hcHub.symm) hbc hbd hac.symm
  | inr e =>
    obtain ⟨hbEdge, rfl⟩ := incident_from_thread (incident_swap hb)
    obtain ⟨hcEdge, rfl⟩ := incident_from_thread hc
    have hc' := other_of_same_edge (hbEdge.trans hcEdge.symm) hbc
    have haHub := (incident_from_hub (incident_swap ha)).1
    have hdHub := (incident_from_hub hd).1
    rcases hm b with h | h
    · exact h (hdHub.trans (congrArg hub hc')) hbd.symm
    · unfold Missing at h
      rw [other_other] at h
      exact h haHub (hac.trans (congrArg color hc'))


/-- Three distinct arms at a hub use every color of `Fin 3`. -/
theorem all_three_colors (hub : Arm E → V) (color : Arm E → Fin 3)
    (hp : Proper hub color) {v : V} {a b c : Arm E}
    (ha : hub a = v) (hb : hub b = v) (hc : hub c = v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (target : Fin 3) :
    ∃ arm, hub arm = v ∧ color arm = target := by
  by_cases hat : color a = target
  · exact ⟨a, ha, hat⟩
  · by_cases hbt : color b = target
    · exact ⟨b, hb, hbt⟩
    · refine ⟨c, hc, ?_⟩
      have hab' := hp.1 (ha.trans hb.symm) hab
      have hac' := hp.1 (ha.trans hc.symm) hac
      have hbc' := hp.1 (hb.trans hc.symm) hbc
      apply Fin.ext
      have habv : (color a).val ≠ (color b).val := fun h => hab' (Fin.ext h)
      have hacv : (color a).val ≠ (color c).val := fun h => hac' (Fin.ext h)
      have hbcv : (color b).val ≠ (color c).val := fun h => hbc' (Fin.ext h)
      have hatv : (color a).val ≠ target.val := fun h => hat (Fin.ext h)
      have hbtv : (color b).val ≠ target.val := fun h => hbt (Fin.ext h)
      omega

/-- The witness is the walk through thread b, the first hub, thread a,
the second hub, and thread c. It is a four-cycle if b and c have the
same thread ID and a simple four-edge path otherwise. -/
theorem alternating_through_saturated_hubs (hub : Arm E → V) (color : Arm E → C)
    (hp : Proper hub color) (a : Arm E) (hubsDistinct : hub a ≠ hub (other a))
    (firstSeesAll : ∀ t, ∃ b, hub b = hub a ∧ color b = t)
    (secondSeesAll : ∀ t, ∃ c, hub c = hub (other a) ∧ color c = t) :
    ∃ b c, hub b = hub a ∧ hub c = hub (other a) ∧ b.1 ≠ a.1 ∧ c.1 ≠ a.1 ∧
      color b = color (other a) ∧ color c = color a := by
  obtain ⟨b, hbHub, hbCol⟩ := firstSeesAll (color (other a))
  obtain ⟨c, hcHub, hcCol⟩ := secondSeesAll (color a)
  have hba : b ≠ a := by
    intro h
    exact hp.2 a (h ▸ hbCol)
  have hac : a ≠ c := by
    intro h
    exact hubsDistinct (h ▸ hcHub)
  refine ⟨b, c, hbHub, hcHub, ?_, ?_, hbCol, hcCol⟩
  · intro h
    have heq := other_of_same_edge h.symm (Ne.symm hba)
    exact hubsDistinct ((congrArg hub heq).symm.trans hbHub).symm
  · intro h
    have heq := other_of_same_edge h.symm hac
    exact hp.2 a (hcCol.symm.trans (congrArg color heq))

/-- Distinct cubic hubs connected by one subdivided edge force a bichromatic
four-edge path or square in every proper three-color assignment. -/
theorem three_color_obstruction (hub : Arm E → V) (color : Arm E → Fin 3)
    (hp : Proper hub color) (a : Arm E) (hubsDistinct : hub a ≠ hub (other a))
    {p q r s : Arm E}
    (hpHub : hub p = hub a) (hqHub : hub q = hub a)
    (hrHub : hub r = hub (other a)) (hsHub : hub s = hub (other a))
    (hap : a ≠ p) (haq : a ≠ q) (hpq : p ≠ q)
    (har : other a ≠ r) (has : other a ≠ s) (hrs : r ≠ s) :
    ∃ b c, hub b = hub a ∧ hub c = hub (other a) ∧ b.1 ≠ a.1 ∧ c.1 ≠ a.1 ∧
      color b = color (other a) ∧ color c = color a :=
  alternating_through_saturated_hubs hub color hp a hubsDistinct
    (all_three_colors hub color hp rfl hpHub hqHub hap haq hpq)
    (all_three_colors hub color hp rfl hrHub hsHub har has hrs)

end SubdivisionPorts
