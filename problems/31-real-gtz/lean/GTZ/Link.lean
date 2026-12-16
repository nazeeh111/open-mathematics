import GTZ.Checker

/-! Each worker can reduce a proof with a short, explicit starting box.
A parent must prove that this box is the very one its inference produces. -/
namespace GTZ.Cert

def same (x y : Domain) : Prop :=
  ∀ i, x.lo i = y.lo i ∧ x.hi i = y.hi i ∧ x.yes i = y.yes i ∧ x.no i = y.no i

instance (x y : Domain) : Decidable (same x y) := by unfold same; infer_instance

theorem link {x y : Domain} (h : Closed y) (e : same x y) : Closed x := by
  intro p hp hx
  apply h p hp
  exact ⟨fun i => by rw [← (e i).1]; exact hx.lo i,
    fun i => by rw [← (e i).2.1]; exact hx.hi i,
    fun i => by rw [← (e i).2.2.1]; exact hx.yes i,
    fun i => by rw [← (e i).2.2.2]; exact hx.no i⟩

end GTZ.Cert
