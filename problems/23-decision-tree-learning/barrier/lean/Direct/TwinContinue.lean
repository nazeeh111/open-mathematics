import Direct.TwinForce

/-! Retain all previously observed questions and exclude an unaffordable fork. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot Direct.Relay

variable {I : Type} [DecidableEq I] {S : Finset I} {t : Test I}
  {K C x y : I → Bool} {i : I}

theorem next_seen (n : t.query K x = some i)
    (r : ∀ j ∈ t.front K x, x j = y j) : i ∈ t.seen y := by
  induction t with
  | stop b => simp [Test.query] at n
  | ask j p u ih =>
    rw [Test.front] at r
    rw [Test.query] at n
    rw [Test.seen]
    by_cases e : K j = true
    · rw [if_pos e] at n r
      rw [← r j (mem_insert_self ..)]
      exact mem_insert_of_mem (ih (x j) n (fun a h => r a (mem_insert_of_mem h)))
    rw [if_neg e] at n
    exact mem_insert.mpr (Or.inl (Option.some.inj n).symm)

/-- The forcing path extends the whole observed prefix, not just the real data. -/
theorem extend_face (ct : I → Bool) (untouched : Disjoint S (t.front K x))
    (hit : face S.toList (label t) x ≠ 0) :
    ∃ z, (∀ j ∈ t.front K x, x j = z j) ∧ t.front K x ∪ S ⊆ t.seen z ∧
      t.paid ct K x ≤ t.toll ct z := by
  obtain ⟨z,r,a⟩ := forcing_path hit
  have d (j) (u : j ∈ t.front K x) : x j = z j :=
    r j (fun h => disjoint_left.mp untouched h u)
  obtain ⟨p,q⟩ := Test.extend (C := ct) d
  exact ⟨z,d,union_subset p a,q⟩

end Direct.Twin
