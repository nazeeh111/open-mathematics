import Prophet58.ChannelLogic

/-! Coverage by overlapping or consecutive intervals is independent
of all the interpretation lemmas. -/
namespace Prophet58.Channel

def Covers (l u : ℕ) : Prop :=
  ∀ k, l ≤ k → k ≤ u → ∃ b : Table,
    b.valid = true ∧ b.meta.zone.low ≤ k ∧ k ≤ b.meta.zone.high

theorem covers (b : Table) (h : b.valid=true) :
    Covers b.meta.zone.low b.meta.zone.high :=
  fun _ a c => ⟨b,h,a,c⟩

theorem combine {l x u : ℕ} (a : Covers l x) (b : Covers (x+1) u) :
    Covers l u := by
  intro k p q
  rcases le_or_gt k x with r|r
  · exact a k p r
  · exact b k r q

end Prophet58.Channel
